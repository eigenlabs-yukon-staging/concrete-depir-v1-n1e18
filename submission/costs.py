"""Cost script: two-server XOR PIR with covering-code tables and cancelling default reads (rules.md revision 6.4).

Standard library only, exact integers, deterministic.

The scheme (proof.md) is the square two-server XOR scheme on 4 KiB blocks (rows x segments) of my a4ad8a8b, with
coded storage. In every segment, row 0 is the default block D; rows 1 .. r-1 are split into groups of m consecutive
rows (and up to m - 1 single rows at the end). Fix K distinct nonzero vectors h_1..h_K of GF(2)^m (the columns of
a parity-check matrix of a binary code of redundancy m and covering radius <= R): every x in GF(2)^m is the sum of
at most R of them. Each group is stored as K + 1 blocks: a copy of D, then for c = 1..K the block
COL_c = XOR of the rows selected by h_c, plus D when |h_c| is even (so every stored "column" has odd weight in the
extended coordinates rows + D). For a group with query bits x (m bits), a server reads the <= R columns of the
fixed decomposition of x (table T(x)) and pads to exactly R reads with the group's D copy. Every column has odd
extended weight, so the number of D's read always has the parity of R + |x|, and D cancels between the two servers
exactly as in the default-read scheme (server 1 reads D once more per segment). The read offsets are the outputs of
a lookup circuit on the group's m query bits (a minterm decoder and balanced OR trees); it depends only on those
bits, so one copy per group index serves all segments. Every cost is a closed form in (N, alpha, code) except one
procedure-defined count, Lam(code) = the gates of that lookup circuit, which this script builds and counts.

This file also builds the actual circuits for a generic block width omega = 2^kappa (the theorem fixes kappa = 15)
and checks, in `small_case_test()`, on small instances (small codes): built gate counts = closed forms, read counts,
distinct-block bounds, read addresses in range, correctness (zero, unit and random databases, every index),
exhaustive privacy and a single-gate ODC scan of every circuit. `table_check()` checks the listed point's lookup
circuit exhaustively over all 2^m group inputs: its gate count, that the decoded columns sum to x, and that no
single-gate replacement {0, 1, a, ~a, b, ~b} leaves the read multiset's linear form unchanged for every x.

Theorem parameters: integers N, alpha and a code (m, R, h_1..h_K) with m >= 2, R >= 1, K >= m, the h_c distinct and
nonzero, covering radius <= R, 2^alpha - 1 >= m, 2^alpha <= N and N mod 2^alpha != 1. See closed_form().
"""
import random
from functools import lru_cache

W = 32768
KAPPA = 15                      # w = 2^KAPPA

ZERO, ONE = -1, -2              # constant nodes (same convention as checkers/reference_circuits.py)

# codes: name -> (m, R, columns h_1..h_K as integers, bit i = row i of the group)
CODES = {
    # listed point: m = 12, R = 4, K = 23 (a [23, 11] binary code with covering radius 4, found by local search
    # and put in a basis where 12 columns are unit vectors)
    "c12": (12, 4, [1, 2, 4, 8, 16, 24, 32, 64, 128, 256, 465, 512, 597, 930, 1024, 1089, 1823, 2048, 2131, 2724,
                    3430, 3469, 3715]),
    # small codes for the small-case test (found by random search among codes whose lookup circuit is irredundant
    # by table_check(); the m = 2 codes tried are not: their offset bits are single literals)
    "c3": (3, 2, [5, 3, 7, 6]),
    "c4": (4, 2, [2, 10, 4, 1, 13]),
    "c4b": (4, 2, [15, 3, 2, 6, 8, 4]),
    "c4h": (4, 1, [10, 5, 12, 6, 11, 9, 1, 8, 7, 2, 15, 13, 14, 4, 3]),     # Hamming: K + 1 = 16 = 2^4
    "c5": (5, 2, [22, 6, 12, 14, 20, 26, 27, 31, 24]),
}


@lru_cache(maxsize=None)
def Dec(d):
    """Gates of the full minterm decoder on d variables (literals are free, negations absorbed)."""
    if d <= 1:
        return 0
    return (1 << d) + Dec(d // 2) + Dec(d - d // 2)


def popc(v):
    return bin(v).count("1")


@lru_cache(maxsize=None)
def table(name):
    """T(x) for every x in GF(2)^m: the decomposition of x into the fewest columns, ties broken by the
    lexicographically least increasing tuple of column indices (1-based); returned as the R slot indices, increasing,
    padded at the end with 0 (= the group's D copy)."""
    m, R, cols = CODES[name]
    K = len(cols)
    best = {0: ()}
    frontier = [((), 0)]
    for r in range(1, R + 1):
        nxt = []
        for tup, v in frontier:
            start = tup[-1] + 1 if tup else 1
            for c in range(start, K + 1):
                t2, v2 = tup + (c,), v ^ cols[c - 1]
                nxt.append((t2, v2))
        nxt.sort()
        for t2, v2 in nxt:
            if v2 not in best:
                best[v2] = t2
        frontier = nxt
    assert len(best) == 1 << m, ("covering radius exceeds R", name)
    return tuple(tuple(best[x]) + (0,) * (R - len(best[x])) for x in range(1 << m))


def code_ok(name):
    m, R, cols = CODES[name]
    return m >= 2 and R >= 1 and len(cols) >= m and len(set(cols)) == len(cols) and \
        all(0 < c < (1 << m) for c in cols) and len(table(name)) == 1 << m


def idx_bits(name):
    K = len(CODES[name][2])
    return max(1, K.bit_length())               # offsets 0..K


def or_tree(c, items):
    """Balanced OR tree over the literal list (adjacent pairs at each level, an odd last item passes up)."""
    while len(items) > 1:
        nxt = [c.OR(items[k], items[k + 1]) for k in range(0, len(items) - 1, 2)]
        if len(items) % 2:
            nxt.append(items[-1])
        items = nxt
    return items[0]


def table_logic(c, xs, name):
    """Lookup circuit of one group: xs = the m query literals (LSB = group row 0). Minterms [x = v] of the full
    split decoder (minterms(): halves floor(m/2) low / ceil(m/2) high), then for each slot j < R and offset bit b the
    balanced OR tree of the minterms of the x (increasing) whose slot-j index has bit b set; an output with no such
    x is the constant 0 (None). Returns idx[j][b] (literals or None)."""
    m, R, cols = CODES[name]
    T = table(name)
    nb = idx_bits(name)
    mt = minterms(c, xs)
    idx = []
    for j in range(R):
        row = []
        for b in range(nb):
            terms = [mt[x] for x in range(1 << m) if (T[x][j] >> b) & 1]
            row.append(or_tree(c, terms) if terms else None)
        idx.append(row)
    return idx


@lru_cache(maxsize=None)
def Lam(name):
    """Gates of one group's lookup circuit (procedure-defined count): built by table_logic() on fresh inputs and
    counted (live gates only)."""
    m = CODES[name][0]
    c = Circuit()
    xs = [lit(c.input()) for _ in range(m)]
    idx = table_logic(c, xs, name)
    return c.size([l[0] for row in idx for l in row if l is not None])


def group_columns(c, rows, D, name):
    """The K column blocks of one group (lists of literals, bitwise): COL_c = XOR, in increasing row order, of the
    rows selected by h_c, then XOR D if |h_c| is even. Identical gates are built once (the builder merges them),
    so columns whose chains begin with the same two rows share those gates."""
    m, R, cols = CODES[name]
    out = []
    for h in cols:
        sel = [rows[i] for i in range(m) if (h >> i) & 1]
        if popc(h) % 2 == 0:
            sel.append(D)
        acc = sel[0]
        for rr in sel[1:]:
            acc = [c.XOR(x, y) for x, y in zip(acc, rr)]
        out.append(acc)
    return out


@lru_cache(maxsize=None)
def col_gates(name):
    """Preprocessing XOR gates per bit of one group (procedure-defined count): group_columns() built on fresh
    one-bit inputs (m rows and D) and its live gates counted. Different groups share no gate: every gate depends on
    the group's own rows (D enters only as the last XOR of a chain)."""
    m = CODES[name][0]
    c = Circuit()
    rows = [[lit(c.input())] for _ in range(m)]
    D = [lit(c.input())]
    cols = group_columns(c, rows, D, name)
    return c.size([col[0][0] for col in cols if col[0][0] not in [r[0][0] for r in rows]])


def params_ok(N, alpha, name):
    m = CODES[name][0]
    return code_ok(name) and alpha >= 1 and (1 << alpha) - 1 >= m and (1 << alpha) <= N and \
        N % (1 << alpha) != 1


def segments(N, alpha):
    A = 1 << alpha
    U = -(-N // A)
    return [min(A, N - u * A) for u in range(U)]


def layout(N, alpha, name):
    """Per segment (u, r_u, G_u, e_u, base_u, length_u) in blocks. Segment storage: offset 0 = row 0 (D); group g
    at offsets 1 + g (K + 1) .. (g + 1)(K + 1): [D copy, COL_1, .., COL_K]; then the single rows
    G_u m + 1 .. G_u m + e_u at offsets 1 + G_u (K + 1) + i. Length = 1 + G_u (K + 1) + e_u."""
    m, R, cols = CODES[name]
    K = len(cols)
    out, base = [], 0
    for u, r in enumerate(segments(N, alpha)):
        G, e = (r - 1) // m, (r - 1) % m
        L = 1 + G * (K + 1) + e
        out.append((u, r, G, e, base, L))
        base += L
    return out


def closed_form(N, alpha, name, kappa=KAPPA):
    """Every quantity of the theorem, for block width omega = 2^kappa (the theorem uses kappa = 15)."""
    assert params_ok(N, alpha, name) and kappa >= 1
    m, R, cols = CODES[name]
    K = len(cols)
    om = 1 << kappa
    A = 1 << alpha
    lay = layout(N, alpha, name)
    U = len(lay)
    Gt = sum(G for (_, _, G, _, _, _) in lay)
    Et = sum(e for (_, _, _, e, _, _) in lay)
    Gmax = max(G for (_, _, G, _, _, _) in lay)
    Sblk = U + (K + 1) * Gt + Et
    R2 = R * Gt + Et
    R1 = R2 + U
    logic = Gmax * Lam(name)          # one lookup circuit per group index g < Gmax, shared by all segments
    GP = om * col_gates(name) * Gt
    # B_j <= min(R_j, Sblk) and U_j <= min(w R_j, S_j): proven upper bounds (every distinct block is addressed by a
    # read node and lies in the structure; every used bit is an output bit of a read and a stored bit)
    s1 = {"S": om * Sblk, "R": R1, "B": min(R1, Sblk), "U": om * min(R1, Sblk), "GA": om * (R1 - U) + logic,
          "GP": GP, "Cq": A - 1, "Ca": om * U}
    s2 = {"S": om * Sblk, "R": R2, "B": min(R2, Sblk), "U": om * min(R2, Sblk), "GA": om * (R2 - U) + logic,
          "GP": GP, "Cq": A - 1, "Ca": om * U}
    GQ = 2 * (A - 1) + Dec(alpha // 2) + Dec(alpha - alpha // 2)
    GR = 3 * om * U + 2 * U + Dec(kappa) - 3
    return {"n0": om * N, "params": {"N": N, "alpha": alpha, "code": name}, "servers": [s1, s2], "GQ": GQ,
            "GR": GR, "kc": "perfect", "kp": "perfect"}


def point(N, alpha, name):
    return closed_form(N, alpha, name, KAPPA)


def scores(p):
    s = p["servers"]
    return {"W": max(W * x["R"] + x["GA"] for x in s), "S": max(x["S"] for x in s),
            "C": max(x["Cq"] + x["Ca"] for x in s), "L": p["GQ"] + p["GR"],
            "P": max(x["S"] + x["GP"] for x in s)}


# ------------------------------------------------------------------------------------------------ circuits
class Circuit:
    """Gate-level builder. A gate is any 2-input Boolean function (table bit 2x+y = f(x, y)), cost 1.
    Literals (wire, negated) let negations be absorbed into the consuming gate's table; constants fold."""

    def __init__(self):
        self.nodes = []         # ("in",) | ("g", table, a, b) | ("read", ...) (read outputs are not gates)
        self.memo = {}

    def input(self):
        self.nodes.append(("in",))
        return len(self.nodes) - 1

    def read_bit(self, info):
        self.nodes.append(("read",) + tuple(info))
        return len(self.nodes) - 1

    def gate(self, table, la, lb):
        """la, lb: literals (wire, neg). Returns a literal. Folds constants / equal inputs, merges duplicates."""
        (a, na), (b, nb) = la, lb
        t = 0
        for x in (0, 1):
            for y in (0, 1):
                if (table >> (2 * (x ^ na) + (y ^ nb))) & 1:
                    t |= 1 << (2 * x + y)
        assert a >= 0 and b >= 0 and a != b, "constant / equal-input gates never arise in these circuits"
        if a > b:
            a, b = b, a
            t = sum(((t >> (2 * y + x)) & 1) << (2 * x + y) for x in (0, 1) for y in (0, 1))
        assert t not in (0, 15, 0b1100, 0b0011, 0b1010, 0b0101)
        key = ("g", t, a, b)
        if key not in self.memo:
            self.nodes.append(key)
            self.memo[key] = len(self.nodes) - 1
        return (self.memo[key], 0)

    def AND(self, la, lb):
        return self.gate(0b1000, la, lb)

    def XOR(self, la, lb):
        return self.gate(0b0110, la, lb)

    def OR(self, la, lb):
        return self.gate(0b1110, la, lb)

    def MUX(self, ls, la, lb):
        """ls ? lb : la  =  a XOR (s AND (a XOR b)): 3 gates."""
        return self.XOR(la, self.AND(ls, self.XOR(la, lb)))

    def size(self, outputs):
        seen, st = set(), [o for o in outputs if o >= 0]
        while st:
            v = st.pop()
            if v in seen:
                continue
            seen.add(v)
            nd = self.nodes[v]
            if nd[0] == "g":
                st += [nd[2], nd[3]]
            elif nd[0] == "read" and len(nd) > 3:
                st += list(nd[3])                  # the read's address wires
        return sum(1 for v in seen if self.nodes[v][0] == "g")


def lit(w):
    return (w, 0)


def minterms(c, bits):
    """All 2^d minterms of the literals `bits` (LSB first) as literals; minterm v is [bits == v].
    d = 0: the constant 1 (None, no gate); d = 1: the literals ~b0, b0 (no gate);
    d >= 2: split h = floor(d/2) low bits, minterm v = AND(high minterm v >> h, low minterm v mod 2^h)."""
    d = len(bits)
    if d == 0:
        return [None]
    if d == 1:
        b0 = bits[0]
        return [(b0[0], b0[1] ^ 1), b0]
    h = d // 2
    lo, hi = minterms(c, bits[:h]), minterms(c, bits[h:])
    return [c.AND(hi[v >> h], lo[v & ((1 << h) - 1)]) for v in range(1 << d)]


def build_preprocess(N, alpha, name, kappa):
    """Inputs: the database x (om*N wires). Outputs: the stored structure in block order (layout()): row 0 and the
    single rows are copied, each group is [D copy, COL_1..COL_K] with COL_c = XOR (in increasing row order) of the
    rows selected by h_c, then XOR D if |h_c| is even (wires for a single row with odd weight)."""
    c = Circuit()
    om = 1 << kappa
    A = 1 << alpha
    m, R, cols = CODES[name]
    x = [c.input() for _ in range(om * N)]
    ds = []

    def row(u, s):
        return [lit(x[(u * A + s) * om + b]) for b in range(om)]
    for (u, r, G, e, base, L) in layout(N, alpha, name):
        assert len(ds) == base * om
        D = row(u, 0)
        ds += D
        for g in range(G):
            rows = [row(u, g * m + 1 + i) for i in range(m)]
            ds += D
            for col in group_columns(c, rows, D, name):
                ds += col
        for i in range(e):
            ds += row(u, G * m + 1 + i)
        assert len(ds) == (base + L) * om
    return c, x, ds


def build_query(alpha):
    """Inputs: s (alpha index wires), coins z_1..z_{2^alpha-1}. Outputs q1 = z, q2_s = z_s XOR [s_wires == s]."""
    c = Circuit()
    s_w = [c.input() for _ in range(alpha)]
    z = [None] + [c.input() for _ in range((1 << alpha) - 1)]          # z[1..A-1]
    h = alpha // 2
    lo, hi = minterms(c, [lit(w) for w in s_w[:h]]), minterms(c, [lit(w) for w in s_w[h:]])
    q2 = [None]
    for s in range(1, 1 << alpha):
        e = c.AND(hi[s >> h], lo[s & ((1 << h) - 1)]) if h >= 1 else hi[s]
        q2.append(c.XOR(lit(z[s]), e))
    q1 = [lit(z[s]) for s in range(1, 1 << alpha)]
    return c, s_w, z[1:], q1, q2[1:]


def build_answer(j, N, alpha, name, kappa):
    """Server j's answer circuit. Inputs q_1..q_{A-1}. Per segment u (base b_u): server 1 reads D at offset 0;
    group g (query bits q_{gm+1..gm+m}) has R slots, slot i at base b_u + 1 + g (K + 1) with the offset idx_i
    (lookup circuit of group g, shared by all segments); single row s = G_u m + 1 + i at offset
    q_s * (1 + G_u (K + 1) + i) (row s, or D). The answer for segment u is the bitwise XOR of its reads. Returns
    (circuit, q wires, answer literals, reads), each read being (base, offset literals LSB first, None = 0)."""
    c = Circuit()
    om = 1 << kappa
    A = 1 << alpha
    m, R, cols = CODES[name]
    K = len(cols)
    q = [None] + [c.input() for _ in range(A - 1)]
    reads, ans = [], []
    logic = {}
    for (u, r, G, e, base, L) in layout(N, alpha, name):
        offs = []
        if j == 1:
            offs.append((base, ()))
        for g in range(G):
            if g not in logic:
                logic[g] = table_logic(c, [lit(q[g * m + 1 + i]) for i in range(m)], name)
            for i in range(R):
                offs.append((base + 1 + g * (K + 1), tuple(logic[g][i])))
        for i in range(e):
            s = G * m + 1 + i
            v = 1 + G * (K + 1) + i
            nb = v.bit_length()
            offs.append((base, tuple(lit(q[s]) if (v >> b) & 1 else None for b in range(nb))))
        blocks = []
        for (bs, ob) in offs:
            rid = len(reads)
            reads.append((bs, ob))
            aw = tuple(l[0] for l in ob if l is not None)
            blocks.append([lit(c.read_bit((rid, b, aw))) for b in range(om)])
        acc = blocks[0]
        for blk in blocks[1:]:
            acc = [c.XOR(x, y) for x, y in zip(acc, blk)]
        ans += acc
    return c, q[1:], ans, reads


def build_reconstruct(N, alpha, kappa):
    """Inputs: offset o (kappa wires), segment u (bits of the index above kappa + alpha), answers A1, A2.
    Output: MUX-tree over u of y_u = XOR_o (e_o AND (A1[u,o] XOR A2[u,o]))."""
    c = Circuit()
    om = 1 << kappa
    U = len(segments(N, alpha))
    ub = (U - 1).bit_length()
    o_w = [c.input() for _ in range(kappa)]
    u_w = [c.input() for _ in range(ub)]
    a1 = [c.input() for _ in range(om * U)]
    a2 = [c.input() for _ in range(om * U)]
    e = minterms(c, [lit(w) for w in o_w])
    ys = []
    for u in range(U):
        acc = None
        for o in range(om):
            d = c.XOR(lit(a1[u * om + o]), lit(a2[u * om + o]))
            t = c.AND(e[o], d)
            acc = t if acc is None else c.XOR(acc, t)
        ys.append(acc)
    items, level = ys, 0                                       # reference-style multiplexer tree
    while len(items) > 1:
        nxt = [c.MUX(lit(u_w[level]), items[k], items[k + 1]) for k in range(0, len(items) - 1, 2)]
        if len(items) % 2:
            nxt.append(items[-1])
        items, level = nxt, level + 1
    return c, o_w, u_w, a1, a2, items[0]
# ------------------------------------------------------------------------------------------ bit-sliced evaluation
def eval_g(t, a, b, mask):
    out = 0
    if t & 1:
        out |= ~a & ~b
    if t & 2:
        out |= ~a & b
    if t & 4:
        out |= a & ~b
    if t & 8:
        out |= a & b
    return out & mask


def lval(val, l, mask):
    w, neg = l
    v = val[w]
    return (~v & mask) if neg else v


def evaluate(c, val, mask, read_fn=None, override=None):
    """Evaluate every node in order. val: dict of input columns. override: {gate: (kind, payload)}."""
    for k, nd in enumerate(c.nodes):
        if nd[0] == "g":
            if override and k in override:
                kind, pl = override[k]
                if kind == "const":
                    val[k] = mask if pl else 0
                else:                                         # ("wire", (w, neg))
                    val[k] = lval(val, pl, mask)
            else:
                val[k] = eval_g(nd[1], val[nd[2]], val[nd[3]], mask)
        elif nd[0] == "read":
            val[k] = read_fn(nd, val)
    return val


class OutOfRange(Exception):
    """A read address outside the stored structure on some execution: never in the scheme's circuits (the test
    fails); in a circuit with one gate replaced (ODC scan) it means the replacement is not a valid circuit, so the
    gate is not removable that way."""


class System:
    """Preprocessing, query, both answers and reconstruction, evaluated on a set of executions (i, z, x)."""

    def __init__(self, N, alpha, name, kappa):
        self.N, self.alpha, self.name, self.kappa = N, alpha, name, kappa
        self.om, self.A = 1 << kappa, 1 << alpha
        self.pc = build_preprocess(N, alpha, name, kappa)
        self.qc = build_query(alpha)
        self.an = {j: build_answer(j, N, alpha, name, kappa) for j in (1, 2)}
        self.rc = build_reconstruct(N, alpha, kappa)
        self.nblocks = sum(L for (_, _, _, _, _, L) in layout(N, alpha, name))

    def prepare(self, execs):
        E = len(execs)
        mask = (1 << E) - 1
        nb = self.om * self.N
        ib = max(1, (nb - 1).bit_length())

        def cols(values, width):
            """Bit-sliced columns: bit e of column p is bit p of values[e] (built as byte bitmaps)."""
            nbytes = (E + 7) // 8
            bufs = [bytearray(nbytes) for _ in range(width)]
            for e, v in enumerate(values):
                byte, bit = e >> 3, 1 << (e & 7)
                while v:
                    low = v & -v
                    bufs[low.bit_length() - 1][byte] |= bit
                    v ^= low
            return [int.from_bytes(bytes(b), "little") for b in bufs]
        icol = cols([ex[0] for ex in execs], ib)
        zcol = cols([ex[1] for ex in execs], self.A - 1)
        xcol = cols([ex[2] for ex in execs], nb)
        want = 0
        for e, ex in enumerate(execs):
            if (ex[2] >> ex[0]) & 1:
                want |= 1 << e
        self.cache = (mask, icol, zcol, xcol, want)
        self.vals, self.readsel = {}, {}
        if hasattr(self, "base"):
            del self.base
        return self.cache

    def stage_pre(self, override=None):
        mask, icol, zcol, xcol, want = self.cache
        c, x, ds = self.pc
        val = {x[p]: xcol[p] for p in range(len(x))}
        evaluate(c, val, mask, override=override)
        if override is None:
            self.vals["P"] = val
        return [lval(val, l, mask) for l in ds]

    def stage_query(self, override=None):
        mask, icol, zcol, xcol, want = self.cache
        c, s_w, z_w, q1, q2 = self.qc
        val = {}
        for kk, w in enumerate(s_w):
            val[w] = icol[self.kappa + kk]
        for kk, w in enumerate(z_w):
            val[w] = zcol[kk]
        evaluate(c, val, mask, override=override)
        if override is None:
            self.vals["Q"] = val
        return {1: [lval(val, l, mask) for l in q1], 2: [lval(val, l, mask) for l in q2]}

    def stage_answer(self, j, DS, Qj, override=None):
        om = self.om
        mask = self.cache[0]
        cj, qw, al, reads = self.an[j]
        vj = {qw[s]: Qj[s] for s in range(self.A - 1)}
        memo = {}

        def read_fn(nd, v):
            rid, b = nd[1], nd[2]
            if rid not in memo:
                base, ob = reads[rid]
                cols = [None if l is None else lval(v, l, mask) for l in ob]
                sels = []
                covered = 0
                for val in range(self.nblocks - base):
                    if val >> len(ob):
                        break
                    sm = mask
                    for bb, col in enumerate(cols):
                        bit = (val >> bb) & 1
                        if col is None:
                            if bit:
                                sm = 0
                                break
                        else:
                            sm &= col if bit else ~col
                    sm &= mask
                    if sm:
                        sels.append((base + val, sm))
                        covered |= sm
                if covered != mask:
                    raise OutOfRange(rid)
                memo[rid] = sels
            res = 0
            for blk, sm in memo[rid]:
                res |= sm & DS[blk * om + b]
            return res
        evaluate(cj, vj, mask, read_fn, override=override)
        if override is None:
            self.vals[j] = vj
            self.readsel[j] = memo
        return [lval(vj, l, mask) for l in al]

    def stage_recon(self, ans, override=None):
        mask, icol, zcol, xcol, want = self.cache
        cr, o_w, u_w, a1, a2, out = self.rc
        vr = {}
        for kk, w in enumerate(o_w):
            vr[w] = icol[kk]
        for kk, w in enumerate(u_w):
            vr[w] = icol[self.kappa + self.alpha + kk]
        for kk in range(len(a1)):
            vr[a1[kk]] = ans[1][kk]
            vr[a2[kk]] = ans[2][kk]
        evaluate(cr, vr, mask, override=override)
        if override is None:
            self.vals["R"] = vr
        return lval(vr, out, mask)

    def run(self, which=None, override=None):
        """Evaluate on the prepared executions; only the stage holding the override (and the later stages)
        is recomputed. `which` names the circuit: "P", "Q", 1, 2 (answer of server 1 / 2) or "R"."""
        if which is None or not hasattr(self, "base"):
            DS = self.stage_pre()
            Q = self.stage_query()
            ans = {j: self.stage_answer(j, DS, Q[j]) for j in (1, 2)}
            self.base = (DS, Q, ans)
        DS, Q, ans = self.base
        if which == "P":
            DS = self.stage_pre(override)
            ans = {j: self.stage_answer(j, DS, Q[j]) for j in (1, 2)}
        elif which == "Q":
            Q = self.stage_query(override)
            ans = {j: self.stage_answer(j, DS, Q[j]) for j in (1, 2)}
        elif which in (1, 2):
            ans = dict(ans)
            ans[which] = self.stage_answer(which, DS, Q[which], override)
        out = self.stage_recon(ans, override if which == "R" else None)
        return DS + Q[1] + Q[2] + ans[1] + ans[2] + [out], self.cache[4]

    def circuits(self):
        return {"P": (self.pc[0], self.pc[2]), "Q": (self.qc[0], self.qc[3] + self.qc[4]),
                1: (self.an[1][0], self.an[1][2]), 2: (self.an[2][0], self.an[2][2]),
                "R": (self.rc[0], [self.rc[5]])}


def odc_findings(sysm, execs):
    """Single-gate replacements {0, 1, a, ~a, b, ~b} that leave every output unchanged on every given
    execution. An empty result proves that no gate of any circuit is removable this way."""
    sysm.prepare(execs)
    base, _ = sysm.run()
    found = []
    for which, (c, outs) in sysm.circuits().items():
        live = set()
        st = [l[0] for l in outs]
        while st:
            v = st.pop()
            if v in live or v < 0:
                continue
            live.add(v)
            if c.nodes[v][0] == "g":
                st += [c.nodes[v][2], c.nodes[v][3]]
            elif c.nodes[v][0] == "read" and len(c.nodes[v]) > 3:
                st += list(c.nodes[v][3])
        for g in sorted(live):
            nd = c.nodes[g]
            if nd[0] != "g":
                continue
            for rep in (("const", 0), ("const", 1), ("wire", (nd[2], 0)), ("wire", (nd[2], 1)),
                        ("wire", (nd[3], 0)), ("wire", (nd[3], 1))):
                try:
                    got, _ = sysm.run(which, {g: rep})
                except OutOfRange:
                    continue
                if got == base:
                    found.append((which, g, rep))
    return found


def confirm_findings(sysm, execs, findings):
    """The subset of `findings` that still change no output on the executions `execs`."""
    sysm.prepare(execs)
    base, _ = sysm.run()
    res = []
    for (which, g, rep) in findings:
        try:
            if sysm.run(which, {g: rep})[0] == base:
                res.append((which, g, rep))
        except OutOfRange:
            pass
    return res


# ------------------------------------------------------------------------------- equivalent-wire and duplicate-read scans
def _live(c, outs):
    live, st = set(), [l for l in outs if l is not None and l >= 0]
    while st:
        v = st.pop()
        if v in live:
            continue
        live.add(v)
        nd = c.nodes[v]
        if nd[0] == "g":
            st += [nd[2], nd[3]]
        elif nd[0] == "read" and len(nd) > 3:
            st += list(nd[3])
    return live


def _descendants(c, g, live):
    fan = {}
    for v in live:
        nd = c.nodes[v]
        srcs = [nd[2], nd[3]] if nd[0] == "g" else (list(nd[3]) if nd[0] == "read" and len(nd) > 3 else [])
        for u in srcs:
            fan.setdefault(u, []).append(v)
    seen, st = set(), list(fan.get(g, []))
    while st:
        v = st.pop()
        if v in seen:
            continue
        seen.add(v)
        st += fan.get(v, [])
    return seen


def equiv_findings(values_by_circuit, mask):
    """values_by_circuit: {name: (circuit, live set, {wire: value column})}. A live gate is padding (rules §5 kind 3)
    if on every execution it equals a constant or another existing wire of its circuit (input, read output or gate)
    that is not its descendant, or that wire's negation. Returns the (circuit, gate, wire, negated) found on the
    given executions (a subset of executions can only over-report)."""
    found = []
    for name, (c, live, val) in values_by_circuit.items():
        index = {}
        for w in sorted(val):
            if w in live or c.nodes[w][0] == "in":
                index.setdefault(val[w], []).append(w)
        for g in sorted(live):
            if c.nodes[g][0] != "g":
                continue
            v = val[g]
            if v == 0 or v == mask:
                found.append((name, g, "const", v != 0))
                continue
            desc = None
            for vv, neg in ((v, False), (~v & mask, True)):
                for w in index.get(vv, []):
                    if w == g:
                        continue
                    if desc is None:
                        desc = _descendants(c, g, live)
                    if w not in desc:
                        found.append((name, g, w, neg))
    return found


def system_scans(sysm, execs):
    """Equivalent-wire scan (rules §5 kind 3, any existing non-descendant wire) of every circuit, and static
    duplicate reads (§5 kind 4): two read nodes of one answer circuit addressing the same block on every given
    execution. Returns (equivalences, duplicate read groups) on these executions."""
    sysm.prepare(execs)
    sysm.run()
    mask = sysm.cache[0]
    vb = {}
    for name, (c, outs) in sysm.circuits().items():
        live = _live(c, [l[0] for l in outs])
        vb[name] = (c, live, sysm.vals[name])
    eq = equiv_findings(vb, mask)
    dup = []
    for j in (1, 2):
        sig = {}
        for rid, sels in sysm.readsel[j].items():
            sig.setdefault(tuple(sorted(sels)), []).append(rid)
        dup += [(j, tuple(r)) for r in sig.values() if len(r) > 1]
    return eq, dup


DSYM, DSYM2 = 1 << 62, 1 << 61          # D of the group's segment, D of the next segment


def col_form(name, cc, shift, dsym):
    """Linear form of block cc of a group whose rows are the symbols shift .. shift + m - 1: cc = 0 is a copy of
    D, cc >= 1 is COL_cc (rows of h_cc, plus D if |h_cc| is even)."""
    cols = CODES[name][2]
    if cc == 0:
        return dsym
    h = cols[cc - 1]
    return (h << shift) | (dsym if popc(h) % 2 == 0 else 0)


def follow_forms(name, model, e=0):
    """Linear forms of the blocks after a group, at offsets K + 1, K + 2, .. (up to 2^nb - 1):
      "next":  the group is followed by group g + 1 of the same segment ([D copy, COL_1, ..]);
      "last":  the group is the last of a full segment: e single rows, then the next segment (its D, then its
               group 0 [D copy, COL_1, ..])."""
    m, R, cols = CODES[name]
    K = len(cols)
    need = (1 << idx_bits(name)) - 1 - K
    out = []
    if model == "next":
        cc = 0
        while len(out) < need:
            out.append(col_form(name, cc % (K + 1), m * (1 + cc // (K + 1)), DSYM))
            cc += 1
    else:
        out = [1 << (2 * m + i) for i in range(e)] + [DSYM2]
        cc = 0
        while len(out) < need:
            out.append(col_form(name, cc % (K + 1), m * (3 + cc // (K + 1)), DSYM2))
            cc += 1
    return out[:need]


def col_check(name):
    """Functional test of the procedure-defined column circuit (group_columns, counted by col_gates): built on fresh
    one-bit inputs (the m rows and D), evaluated on all 2^(m+1) inputs, every column output equals its specified
    function XOR_{i in h_c} row_i XOR [|h_c| even] D. Returns the number of inputs checked."""
    m, R, cols = CODES[name]
    c = Circuit()
    rin = [c.input() for _ in range(m)]
    din = c.input()
    outs = group_columns(c, [[lit(w)] for w in rin], [lit(din)], name)
    E = 1 << (m + 1)
    mask = (1 << E) - 1
    val = {}
    for i, w in enumerate(rin + [din]):
        col = 0
        for v in range(E):
            if (v >> i) & 1:
                col |= 1 << v
        val[w] = col
    evaluate(c, val, mask)
    got = [lval(val, o[0], mask) for o in outs]
    for v in range(E):
        rows, d = v & ((1 << m) - 1), (v >> m) & 1
        for cc, h in enumerate(cols):
            want = (popc(rows & h) + (d if popc(h) % 2 == 0 else 0)) & 1
            assert ((got[cc] >> v) & 1) == want, ("column circuit", name, cc, v)
    return E


def table_check(name, model="next", e=0):
    """Exhaustive check of one group's lookup circuit over all 2^m inputs x:
      (1) its live gate count is Lam(name);
      (2) the R decoded offsets are in [0, K] and the XOR of their linear forms is x plus (R + |x| mod 2) D
          (that is: the columns sum to x and the D parity is R + |x|);
      (3) single-gate ODC: for every live gate and every replacement {0, 1, a, ~a, b, ~b}, some x changes the XOR
          of the linear forms of the R blocks read (offsets beyond K address the next group, modelled exactly by
          follow_forms(model, e)). Since the forms of different read multisets differ, such an x and a suitable database change
          the answer; with no such x the gate would be removable. Returns the number of (gate, replacement) pairs
          checked; raises on any failure."""
    m, R, cols = CODES[name]
    K = len(cols)
    nb = idx_bits(name)
    fol = follow_forms(name, model, e)
    c = Circuit()
    xin = [c.input() for _ in range(m)]
    idx = table_logic(c, [lit(w) for w in xin], name)
    outs = [(j, b, l) for j in range(R) for b, l in enumerate(idx[j]) if l is not None]
    assert c.size([l[0] for (_, _, l) in outs]) == Lam(name), ("Lam", name)
    E = 1 << m
    mask = (1 << E) - 1
    val = {}
    for i, w in enumerate(xin):
        col = 0
        for x in range(E):
            if (x >> i) & 1:
                col |= 1 << x
        val[w] = col
    evaluate(c, val, mask)
    base_out = {(j, b): lval(val, l, mask) for (j, b, l) in outs}

    def offsets(outcols, x):
        return [sum(1 << b for b in range(nb) if (j, b) in outcols and (outcols[(j, b)] >> x) & 1)
                for j in range(R)]

    def form(offs):
        f = 0
        for o in offs:
            f ^= col_form(name, o, 0, DSYM) if o <= K else fol[o - K - 1]
        return f
    T = table(name)
    for x in range(E):
        offs = offsets(base_out, x)
        assert tuple(offs) == T[x], ("lookup circuit != T(x)", name, x, offs, T[x])
        assert all(0 <= o <= K for o in offs), ("offset range", name, x)
        assert form(offs) == x | (DSYM if (R + popc(x)) % 2 else 0), ("decode", name, x, offs)
    # live set and fan-out
    live, st = set(), [l[0] for (_, _, l) in outs]
    while st:
        v = st.pop()
        if v in live:
            continue
        live.add(v)
        nd = c.nodes[v]
        if nd[0] == "g":
            st += [nd[2], nd[3]]
    fan = {}
    for v in live:
        nd = c.nodes[v]
        if nd[0] == "g":
            for u in (nd[2], nd[3]):
                fan.setdefault(u, []).append(v)
    outs_of = {}
    for (j, b, l) in outs:
        outs_of.setdefault(l[0], []).append((j, b, l[1]))
    eq = equiv_findings({"T": (c, live | set(xin), val)}, mask)
    assert not eq, ("table: gate equivalent to another wire", name, eq[:5])
    checked = 0
    for g in sorted(v for v in live if c.nodes[v][0] == "g"):
        nd = c.nodes[g]
        # the cone of g, in topological (index) order
        cone, st = set(), list(fan.get(g, []))
        while st:
            v = st.pop()
            if v in cone:
                continue
            cone.add(v)
            st += fan.get(v, [])
        cone = sorted(cone)
        for rep in (("const", 0), ("const", 1), ("wire", (nd[2], 0)), ("wire", (nd[2], 1)),
                    ("wire", (nd[3], 0)), ("wire", (nd[3], 1))):
            checked += 1
            kind, pl = rep
            newv = {g: (mask if pl else 0) if kind == "const" else lval(val, pl, mask)}
            for v in cone:
                n2 = c.nodes[v]
                a_ = newv.get(n2[2], val[n2[2]])
                b_ = newv.get(n2[3], val[n2[3]])
                newv[v] = eval_g(n2[1], a_, b_, mask)
            newout = dict(base_out)
            delta = 0
            for v, nv in newv.items():
                for (j, b, neg) in outs_of.get(v, []):
                    col = (~nv & mask) if neg else nv
                    newout[(j, b)] = col
                    delta |= col ^ base_out[(j, b)]
            ok = False
            while delta:
                low = delta & -delta
                x = low.bit_length() - 1
                delta ^= low
                if form(offsets(newout, x)) != form(offsets(base_out, x)):
                    ok = True
                    break
            assert ok, ("table ODC: removable gate", name, g, rep)
    return checked


SMALL_CASES = [            # (N, alpha, code, kappa)
    (4, 2, "c3", 1), (6, 2, "c3", 1), (8, 2, "c3", 2), (12, 2, "c3", 1), (10, 3, "c3", 1), (8, 3, "c4", 1),
    (13, 3, "c4", 1), (16, 4, "c4", 1), (26, 4, "c4", 1), (16, 3, "c5", 1), (16, 4, "c5", 1), (14, 3, "c4h", 1),
    (16, 3, "c4b", 1),
]


def simulate_reads(N, alpha, name, kappa):
    """R_j, worst-case distinct blocks B_j and used bits U_j, by evaluating the address logic on every query
    q in {0,1}^{A-1} (A <= 16; otherwise on 4096 random queries plus the all-ones and zero queries)."""
    A = 1 << alpha
    om = 1 << kappa
    rng = random.Random(7)
    if A <= 16:
        qs = list(range(1 << (A - 1)))
    else:
        qs = [0, (1 << (A - 1)) - 1] + [rng.getrandbits(A - 1) for _ in range(4096)]
    E = len(qs)
    mask = (1 << E) - 1
    qcol = [0] * (A - 1)
    for e, qv in enumerate(qs):
        for s in range(A - 1):
            if (qv >> s) & 1:
                qcol[s] |= 1 << e
    res = {}
    for j in (1, 2):
        c, qw, al, reads = build_answer(j, N, alpha, name, kappa)
        val = {qw[s]: qcol[s] for s in range(A - 1)}
        evaluate(c, val, mask, read_fn=lambda nd, v: 0)
        addr_cols = []
        for (base, ob) in reads:
            addr_cols.append((base, [None if l is None else lval(val, l, mask) for l in ob]))
        Bmax = 0
        for e in range(E):
            blocks = set()
            for base, cols in addr_cols:
                off = sum(1 << b for b, col in enumerate(cols) if col is not None and (col >> e) & 1)
                blocks.add(base + off)
            Bmax = max(Bmax, len(blocks))
        res[j] = {"R": len(reads), "B": Bmax, "U": om * Bmax}
    return res


def small_case_test(cases=SMALL_CASES, verbose=False):
    rng = random.Random(20261231)
    checked = 0
    for (N, alpha, name, kappa) in cases:
        assert params_ok(N, alpha, name), (N, alpha, name)
        cf = closed_form(N, alpha, name, kappa)
        sysm = System(N, alpha, name, kappa)
        om, A = 1 << kappa, 1 << alpha
        m = CODES[name][0]
        n0 = om * N
        # 1. gate counts and message lengths of the built circuits equal the closed forms
        cp, _, ds = sysm.pc
        sv1 = cf["servers"][0]
        assert len(ds) == sv1["S"] and cp.size([l[0] for l in ds]) == sv1["GP"], ("GP", N, alpha, name)
        c, s_w, z_w, q1, q2 = sysm.qc
        assert c.size([l[0] for l in q2]) == cf["GQ"] and len(q1) == len(q2) == sv1["Cq"], ("GQ", N, alpha)
        for j in (1, 2):
            cj, _, al, reads = sysm.an[j]
            sv = cf["servers"][j - 1]
            assert cj.size([l[0] for l in al]) == sv["GA"], ("GA", j, N, alpha, name, cj.size([l[0] for l in al]),
                                                             sv["GA"])
            assert len(reads) == sv["R"] and len(al) == sv["Ca"], ("R/Ca", j)
        cr, _, _, _, _, out = sysm.rc
        assert cr.size([out[0]]) == cf["GR"], ("GR", N, alpha, kappa)
        # 2. read nodes, worst-case distinct blocks and used bits (claimed as upper bounds)
        sim = simulate_reads(N, alpha, name, kappa)
        for j in (1, 2):
            sv = cf["servers"][j - 1]
            assert sim[j]["R"] == sv["R"] and sim[j]["B"] <= sv["B"] and sim[j]["U"] <= sv["U"], ("RBU", j, sim)
        # 3. privacy: for every index, q1 = z and q2 takes each value of {0,1}^{A-1} exactly once over the coins
        if A <= 8:
            zs = list(range(1 << (A - 1)))
            execs = [(i, zz, 0) for i in range(n0) for zz in zs]
            sysm.prepare(execs)
            outs, _ = sysm.run()
            off = len(ds)
            for i in range(n0):
                seen2 = set()
                for t, zz in enumerate(zs):
                    e = i * len(zs) + t
                    assert sum(((outs[off + kk] >> e) & 1) << kk for kk in range(A - 1)) == zz
                    seen2.add(sum(((outs[off + A - 1 + kk] >> e) & 1) << kk for kk in range(A - 1)))
                assert len(seen2) == len(zs), ("privacy", i)
            checked += len(execs)
        # 4. correctness on the zero, every unit and 8 random databases, every index, all coin strings (A <= 8)
        #    or the zero, all-ones and 14 random coin strings (every read address is checked in range as well)
        dbs = [0] + [1 << p for p in range(n0)] + [rng.getrandbits(n0) for _ in range(8)]
        coins = (list(range(1 << (A - 1))) if A <= 8 else
                 [0, (1 << (A - 1)) - 1] + [rng.getrandbits(A - 1) for _ in range(14)])
        execs = [(i, zz, x) for x in dbs for i in range(n0) for zz in coins]
        sysm.prepare(execs)
        outs, want = sysm.run()
        assert outs[-1] == want, ("correctness", N, alpha, name, kappa)
        checked += len(execs)
        # 5. single-gate ODC scan over all circuits (testing a subset of executions can only over-report)
        sdb = [0, (1 << n0) - 1] + [rng.getrandbits(n0) for _ in range(10)]
        if A <= 8:
            sco = list(range(1 << (A - 1)))
        else:
            # every pattern of a group's m bits, repeated in every group, plus random coin strings
            G0 = (A - 1) // m
            pats = []
            for v in range(1 << m):
                rest = rng.getrandbits(A - 1) >> (G0 * m) << (G0 * m)
                pats.append(sum(v << (g * m) for g in range(G0)) | rest)
            sco = [0, (1 << (A - 1)) - 1] + pats + [rng.getrandbits(A - 1) for _ in range(40)]
        sub = [(i, zz, x) for x in sdb for i in range(n0) for zz in sco]
        f = odc_findings(sysm, sub)
        if f and A - 1 <= 15:
            ext = [(i, zz, x) for x in [rng.getrandbits(n0) for _ in range(10)] for i in (0, n0 - 1)
                   for zz in range(1 << (A - 1))]
            f = confirm_findings(sysm, ext, f)
        assert not f, ("odc", N, alpha, name, kappa, f[:5])
        # 6. equivalent wires (any existing non-descendant wire or its negation) and static duplicate reads
        eq, dup = system_scans(sysm, sub)
        if eq or dup:
            # re-test on 30 fresh random databases x every index x (every coin string when A <= 8, otherwise the
            # coins above plus 300 fresh random ones): a true equivalence or duplicate survives every execution
            ext = [(i, zz, x) for x in [rng.getrandbits(n0) for _ in range(30)] for i in range(n0)
                   for zz in (range(1 << (A - 1)) if A <= 8 else sco + [rng.getrandbits(A - 1) for _ in range(300)])]
            eq2, dup2 = system_scans(sysm, ext)
            eq = [f_ for f_ in eq if f_ in eq2]
            dup = [d_ for d_ in dup if d_ in dup2]
        assert not eq and not dup, ("equivalent wire / duplicate read", N, alpha, name, kappa, eq[:5], dup[:5])
        if verbose:
            print("ok", (N, alpha, name, kappa), "R1", cf["servers"][0]["R"], "GA1", cf["servers"][0]["GA"],
                  "execs", len(execs), flush=True)
    return checked


# --------------------------------------------------------------------------------------------- native points
PARAMS = [(10 ** 18 // W, 30, "c12")]   # N = 30,517,578,125,000 blocks (n0 = 10^18), alpha = 30, m = 12, R = 4


def native_points():
    return [point(N, al, nm) for N, al, nm in PARAMS]


def _pid(p):
    return "cov%da%d%s" % (p["params"]["N"], p["params"]["alpha"], p["params"]["code"])


def _yukon_entrypoint():
    import json as _json
    import sys as _sys
    raw = _sys.stdin.read().strip()
    if not raw:
        for p in native_points():
            print(_pid(p), p["n0"], scores(p))
        return
    req = _json.loads(raw)
    mode = req.get("mode")
    if mode == "small_case_test":
        checked = small_case_test()
        tchecked = {nm: table_check(nm) for nm in sorted(CODES)}
        cchecked = {nm: col_check(nm) for nm in sorted(CODES)}
        for (N, al, nm) in PARAMS:
            # the listed point's lookup circuit, also as the last group of a full segment (followed by the
            # e = (2^alpha - 1) mod m single rows and the next segment)
            tchecked[nm + ":last"] = table_check(nm, "last", ((1 << al) - 1) % CODES[nm][0])
        print(_json.dumps({"mode": "small_case_test", "passed": True, "checked": checked,
                           "table_checked": tchecked, "column_checked": cchecked,
                           "cases": [list(c) for c in SMALL_CASES]}))
    elif mode == "size":
        k = int(req["k"])
        out = []
        for p in native_points():
            s1, s2 = p["servers"]
            out.append({
                "id": _pid(p),
                "n0": str(p["n0"]),
                "s1": [str(s1[f]) for f in ("S", "R", "B", "U", "GA", "GP", "Cq", "Ca")],
                "s2": [str(s2[f]) for f in ("S", "R", "B", "U", "GA", "GP", "Cq", "Ca")],
                "gq": str(p["GQ"]), "gr": str(p["GR"]), "kc": "p", "kp": "p",
            })
        res = {"mode": "size", "k": k, "count": len(out), "pts": out, "nominations": []}
        if k == 18:
            res["candidate"] = {"conversion": {"kind": "pad", "x": out[0]["id"], "y": "", "a": "1", "b": "1"},
                                "scores": {kk: str(v) for kk, v in scores(native_points()[0]).items()}}
        print(_json.dumps(res))
    else:
        raise ValueError("unknown mode: %r" % (mode,))


if __name__ == "__main__":
    _yukon_entrypoint()
