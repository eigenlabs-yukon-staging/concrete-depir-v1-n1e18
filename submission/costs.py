"""Cost script: two-server XOR PIR with parity tables and cancelling default reads (rules.md revision 6.4).

Standard library only, exact integers, deterministic.

The scheme (proof.md) is the square two-server XOR scheme on 4 KiB blocks (rows x segments). In every segment, row 0
is the default block D; rows 1 .. r-1 are split into groups of k = 2^a - 1 consecutive rows (and up to k - 1 single
rows at the end), and each group is stored with one extra block, the XOR P of its k rows. For a group with query
bits x (k bits), a server reads either the rows selected by x, or P and the rows NOT selected by x (whichever is at
most h = (k - 1)/2 rows), padding to exactly t = h + 1 reads with reads of D; since k is odd the number of D reads
always has the parity of |x| + h + 1, so D cancels between the two servers exactly as in the default-read scheme
(server 1 reads D once more per segment). The read addresses are computed by a small per-group circuit (majority,
complement, compaction). Every cost of the theorem is a closed form in (N, alpha, a); `point()` evaluates exactly
those expressions. The rest of this file builds the actual circuits for a generic block width omega = 2^kappa (the
theorem fixes kappa = 15, omega = w = 32768) and, in `small_case_test()`, checks on small instances:

  * the gate counts of the built preprocessing / query / answer / reconstruction circuits equal the closed forms;
  * read counts, worst-case distinct blocks and used stored bits equal the closed forms; every read address lies
    inside the stored structure on every execution;
  * correctness on every index, on all or sampled coin strings, on the zero, every unit and random databases (for
    fixed index and coins every circuit is XOR-linear in the data, so unit databases prove every database);
  * perfect privacy: for every index the multiset of queries over all coin strings is the full cube, once;
  * no single gate of any circuit is replaceable by {0, 1, a, ~a, b, ~b} (own inputs) without changing some output
    (stored structure, queries, answers, reconstruction output) on some execution; there are no NOT gates.

Theorem parameters: integers N, alpha, a with 2 <= a, a | alpha, 2^alpha <= N; k = 2^a - 1, h = 2^(a-1) - 1,
t = 2^(a-1); U = ceil(N / 2^alpha); segment u has r_u rows (2^alpha, the last rho = N - (U-1) 2^alpha >= 1);
G_u = floor((r_u - 1)/k) groups and e_u = (r_u - 1) mod k single rows.  See closed_form() for every quantity.
"""
import os
import random
import sys
import time
from functools import lru_cache

W = 32768
KAPPA = 15                      # w = 2^KAPPA

ZERO, ONE = -1, -2              # constant nodes (same convention as checkers/reference_circuits.py)


@lru_cache(maxsize=None)
def Dec(d):
    """Gates of the full minterm decoder on d variables (literals are free, negations absorbed)."""
    if d <= 1:
        return 0
    return (1 << d) + Dec(d // 2) + Dec(d - d // 2)


@lru_cache(maxsize=None)
def Pop(a):
    """Gates of the popcount circuit on 2^a - 1 bits (a output bits): two halves plus a ripple adder with the
    middle bit as carry-in, 5 gates per position."""
    if a <= 1:
        return 0
    return 2 * Pop(a - 1) + 5 * (a - 1)


def Maj(a):
    """Gates of the majority circuit on k = 2^a - 1 bits: two half popcounts and the carry chain only."""
    return 2 * Pop(a - 1) + 4 * (a - 1)


@lru_cache(maxsize=None)
def logic_gates(a, first):
    """Address-logic gates of one group (procedure-defined count, proof.md section 4.2.3): group_logic() built on
    fresh inputs (with slot enables unless `first`) and its live gates counted (majority, complement, the two
    thermometers, enables, index chains; identical gates are built once)."""
    k = (1 << a) - 1
    c = Circuit()
    xin = [lit(c.input()) for _ in range(k)]
    flip, sel, idx = group_logic(c, xin, a, not first)
    outs = [flip[0]] + [l[0] for row in idx for l in row if l is not None]
    outs += [l[0] for l in sel] if sel else []
    return c.size(outs)


def params_ok(N, alpha, a):
    return a >= 3 and alpha % a == 0 and alpha >= a and (1 << alpha) <= N and N % (1 << alpha) != 1


def segments(N, alpha):
    A = 1 << alpha
    U = -(-N // A)
    return [min(A, N - u * A) for u in range(U)]


def layout(N, alpha, a):
    """Per segment (u, r_u, G_u, e_u, base_u, length_u) in blocks. Segment storage: frame f = 0 .. G_u, each of
    2^a blocks; position 0 of frame 0 is row 0 (the default block D), position 0 of frame f >= 1 is P_{f-1}, the
    parity of group f-1; positions 1..k of frame f < G_u are the rows f k + 1 .. f k + k; positions 1 .. e_u of
    frame G_u are the single rows G_u k + 1 .. G_u k + e_u. Length = G_u 2^a + 1 + e_u = r_u + G_u."""
    k = (1 << a) - 1
    out, base = [], 0
    for u, r in enumerate(segments(N, alpha)):
        G, e = (r - 1) // k, (r - 1) % k
        L = (G << a) + 1 + e
        out.append((u, r, G, e, base, L))
        base += L
    return out


def closed_form(N, alpha, a, kappa=KAPPA):
    """Every quantity of the theorem, for block width omega = 2^kappa (the theorem uses kappa = 15)."""
    assert params_ok(N, alpha, a) and kappa >= 1
    om = 1 << kappa
    A = 1 << alpha
    t = 1 << (a - 1)
    k = (1 << a) - 1
    lay = layout(N, alpha, a)
    U = len(lay)
    Gt = sum(G for (_, _, G, _, _, _) in lay)
    Et = sum(e for (_, _, _, e, _, _) in lay)
    Gmax = max(G for (_, _, G, _, _, _) in lay)
    Sblk = N + Gt
    R2 = t * Gt + Et
    R1 = R2 + U
    assert R1 <= N < Sblk     # B_j <= R_j <= S_j / w (proof.md section 4.2)
    # the address logic of group g depends only on the query bits q_{gk+1..gk+k}, the same in every segment, so it
    # is built once for g = 0 .. Gmax - 1 and shared by all segments (group 0 without slot enables)
    logic = logic_gates(a, True) + (Gmax - 1) * logic_gates(a, False) if Gmax > 0 else 0
    s1 = {"S": om * Sblk, "R": R1, "B": R1, "U": om * R1, "GA": om * (R1 - U) + logic, "GP": om * (k - 1) * Gt,
          "Cq": A - 1, "Ca": om * U}
    s2 = {"S": om * Sblk, "R": R2, "B": R2, "U": om * R2, "GA": om * (R2 - U) + logic, "GP": om * (k - 1) * Gt,
          "Cq": A - 1, "Ca": om * U}
    GQ = 2 * (A - 1) + Dec(alpha // 2) + Dec(alpha - alpha // 2)
    GR = 3 * om * U + 2 * U + Dec(kappa) - 3
    return {"n0": om * N, "params": {"N": N, "alpha": alpha, "a": a}, "servers": [s1, s2], "GQ": GQ, "GR": GR,
            "kc": "perfect", "kp": "perfect"}


def point(N, alpha, a):
    return closed_form(N, alpha, a, KAPPA)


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
    """All 2^d minterms of the wires `bits` (LSB first) as literals; minterm v is [bits == v].
    d = 0: the constant 1 (no gate); d = 1: the literals ~b0, b0 (no gate);
    d >= 2: split h = floor(d/2) low bits, minterm v = AND(high minterm v >> h, low minterm v mod 2^h)."""
    d = len(bits)
    if d == 0:
        return [None]
    if d == 1:
        return [(bits[0], 1), (bits[0], 0)]
    h = d // 2
    lo, hi = minterms(c, bits[:h]), minterms(c, bits[h:])
    return [c.AND(hi[v >> h], lo[v & ((1 << h) - 1)]) for v in range(1 << d)]


def popcount(c, xs):
    """Popcount of 2^a - 1 literals xs (a output literals, LSB first): popcount of the first and last 2^(a-1) - 1
    bits, added by a ripple adder with the middle bit as carry-in (per position: t = A xor B, s = t xor c,
    c' = (A and B) or (c and t))."""
    if len(xs) == 1:
        return [xs[0]]
    m = len(xs) // 2
    pa, pb, cin = popcount(c, xs[:m]), popcount(c, xs[m + 1:]), xs[m]
    out = []
    for i in range(len(pa)):
        t = c.XOR(pa[i], pb[i])
        out.append(c.XOR(t, cin))
        cin = c.OR(c.AND(pa[i], pb[i]), c.AND(cin, t))
    return out + [cin]


def majority(c, xs):
    """[popcount(xs) >= (len(xs) + 1)/2] for len(xs) = 2^a - 1: the carry-out of the top ripple adder only."""
    m = len(xs) // 2
    pa, pb, cin = popcount(c, xs[:m]), popcount(c, xs[m + 1:]), xs[m]
    for i in range(len(pa)):
        t = c.XOR(pa[i], pb[i])
        cin = c.OR(c.AND(pa[i], pb[i]), c.AND(cin, t))
    return cin


def thermometer(c, ys, h):
    """Prefix thresholds over the literal sequence ys (|ys| <= h + 1 here): T[(u, j)] = [ones among ys[:u] >= j]
    for 1 <= u <= len(ys), 1 <= j <= min(u, h) (T[(u, j)] = 0 for j > u is not built):
      a_{i,j} = ys[i] (j = 1) or ys[i] AND T[(i, j-1)] (j >= 2);
      T[(i+1, j)] = a_{i,j} if j = i + 1, else T[(i, j)] OR a_{i,j}."""
    T = {}
    for i, yi in enumerate(ys):
        for j in range(1, min(i + 1, h) + 1):
            aij = yi if j == 1 else c.AND(yi, T[(i, j - 1)])
            T[("a", i, j)] = aij
            T[(i + 1, j)] = aij if j == i + 1 else c.OR(T[(i, j)], aij)
    return T


def side_terms(T, j, L, F, h):
    """Index-bit terms of one side for its j-th one. The j-th one of a sequence of length L sits at p in [j-1, L-1]
    (if it exists, i.e. T[(L, j)] = 1). For a function F of p, F(p) AND [it exists] is the XOR of
      T[(L, j)]           if F(j-1) + #{u in [j, L-1] : F(u) != F(u-1)} is odd,
      T[(u, j)]           for each u in [j, L-1] with F(u) != F(u-1),
    because [p >= u] AND [exists] = T[(L, j)] XOR T[(u, j)] (T[(u, j)] = [p < u]). Returns that list of literals."""
    if j == h and L == h + 1 and h >= 2:
        # the h-th one of the left side (L = h + 1, j = h) is at p = h - 1 or p = h, and since |y| <= h,
        # [p = h] = a_{h,h} exactly (T[(h, h)] AND y_h = 0): use the existing wires instead of XORs of thresholds
        # (T[(L, j)] XOR T[(L-1, j)] would equal the existing wire a_{h,h})
        f0, f1 = F(L - 2), F(L - 1)
        if f0 and f1:
            return [T[(L, j)]]
        if f0:
            return [T[(L - 1, j)]]
        if f1:
            return [T[("a", L - 1, j)]]
        return []
    ch = [u for u in range(j, L) if F(u) != F(u - 1)]
    terms = [T[(L, j)]] if (F(j - 1) + len(ch)) % 2 else []
    return terms + [T[(u, j)] for u in ch]


def group_logic(c, xs, a, with_sel):
    """Address logic of one group (proof.md section 3.3). xs: the k = 2^a - 1 query literals of the group.
    Returns (flip, sel, idx): flip = [|x| >= h + 1]; y = x xor flip has weight <= h. Two-sided compaction: the
    j-th one of y among positions 0..h (from the left) goes to slot j, the j-th one among positions h+1..2h
    counted from the right goes to slot h + 1 - j (no slot receives two, since the two counts add up to |y| <= h).
    For slot j = 1..h, sel[j-1] = [slot j receives a position] (only if with_sel) and idx[j-1] = the a bits (LSB
    first) of 1 + (that position), all zero when the slot is empty; entries are literals or None (constant 0).
    Index bit b of slot s is the XOR (a chain, terms in the order: left terms, then right terms, each by increasing
    u, the T[(L, j)] term first) of side_terms() of the left side (j = s, F(p) = bit b of p + 1) and of the right side
    (j = h + 1 - s, p = rank from the right, position 2h - p, F(p) = bit b of 2h + 1 - p)."""
    k, h = (1 << a) - 1, (1 << (a - 1)) - 1
    flip = majority(c, xs)
    y = [c.XOR(x, flip) for x in xs]
    TL = thermometer(c, y[:h + 1], h)
    TR = thermometer(c, y[h + 1:][::-1], h)
    sel = [c.OR(TL[(h + 1, s)], TR[(h, h + 1 - s)]) for s in range(1, h + 1)] if with_sel else None
    idx = []
    for s in range(1, h + 1):
        jr = h + 1 - s
        row = []
        for b in range(a):
            terms = side_terms(TL, s, h + 1, lambda p, b=b: ((p + 1) >> b) & 1, h)
            terms += side_terms(TR, jr, h, lambda p, b=b: ((2 * h + 1 - p) >> b) & 1, h)
            acc = None
            for t in terms:
                acc = t if acc is None else c.XOR(acc, t)
            row.append(acc)
        idx.append(row)
    return flip, sel, idx


def build_preprocess(N, alpha, a, kappa):
    """Inputs: the database x (om*N wires). Outputs: the stored structure in block order (layout()): rows are
    copied (wires), each parity block P_g is the XOR of the group's k rows: (k - 1) gates per bit."""
    c = Circuit()
    om = 1 << kappa
    A = 1 << alpha
    k = (1 << a) - 1
    x = [c.input() for _ in range(om * N)]
    ds = []

    def row(u, s):
        return [lit(x[(u * A + s) * om + b]) for b in range(om)]
    for (u, r, G, e, base, L) in layout(N, alpha, a):
        assert len(ds) == base * om
        blocks = [row(u, 0)]
        for g in range(G):
            rows = [row(u, g * k + 1 + i) for i in range(k)]
            if g > 0:
                pass
            blocks += rows
            par = rows[0]
            for rr in rows[1:]:
                par = [c.XOR(p, q) for p, q in zip(par, rr)]
            blocks.append(par)                      # P_g at frame g + 1, position 0
        blocks += [row(u, G * k + 1 + i) for i in range(e)]
        # reorder into frames: frame f = [P_{f-1} or row 0] + rows of group f (or the singles)
        frames = [blocks[0]]
        p = 1
        for g in range(G):
            frames += blocks[p:p + k]
            frames.append(blocks[p + k])
            p += k + 1
        frames += blocks[p:]
        assert len(frames) == L
        for blk in frames:
            ds += blk
    return c, x, ds


def build_query(alpha):
    """Inputs: s (alpha index wires), coins z_1..z_{2^alpha-1}. Outputs q1 = z, q2_s = z_s XOR [s_wires == s]."""
    c = Circuit()
    s_w = [c.input() for _ in range(alpha)]
    z = [None] + [c.input() for _ in range((1 << alpha) - 1)]          # z[1..A-1]
    h = alpha // 2
    lo, hi = minterms(c, s_w[:h]), minterms(c, s_w[h:])
    q2 = [None]
    for s in range(1, 1 << alpha):
        e = c.AND(hi[s >> h], lo[s & ((1 << h) - 1)])
        q2.append(c.XOR(lit(z[s]), e))
    q1 = [lit(z[s]) for s in range(1, 1 << alpha)]
    return c, s_w, z[1:], q1, q2[1:]


def build_answer(j, N, alpha, a, kappa):
    """Server j's answer circuit. Inputs q_1..q_{A-1}. Per segment u (base b_u): server 1 reads D at offset 0;
    group g (query bits q_{gk+1..gk+k}) has slot 0 at offset flip * (g+1) 2^a (P_g or D) and slots 1..h at offset
    sel_j * g 2^a + idx_j (row g k + idx_j, or D when idx_j = 0); single row s at offset q_s * (s + G_u). The answer
    for segment u is the bitwise XOR of its reads. Returns (circuit, q wires, answer literals, reads), where each
    read is (base, offset literals LSB first, None = constant 0)."""
    c = Circuit()
    om = 1 << kappa
    A = 1 << alpha
    k, h = (1 << a) - 1, (1 << (a - 1)) - 1
    q = [None] + [c.input() for _ in range(A - 1)]
    reads, ans = [], []
    for (u, r, G, e, base, L) in layout(N, alpha, a):
        nb = max(1, (L - 1).bit_length())
        offs = []
        if j == 1:
            offs.append([None] * nb)
        for g in range(G):
            xs = [lit(q[g * k + 1 + i]) for i in range(k)]
            flip, sel, idx = group_logic(c, xs, a, g > 0)
            v0 = (g + 1) << a
            offs.append([flip if (v0 >> b) & 1 else None for b in range(nb)])
            for jj in range(h):
                ob = []
                for b in range(nb):
                    if b < a:
                        ob.append(idx[jj][b])
                    else:
                        ob.append(sel[jj] if (g >> (b - a)) & 1 else None)
                offs.append(ob)
        for i in range(e):
            s = G * k + 1 + i
            v = (G << a) + 1 + i
            offs.append([lit(q[s]) if (v >> b) & 1 else None for b in range(nb)])
        blocks = []
        for ob in offs:
            rid = len(reads)
            reads.append((base, tuple(ob)))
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
    e = minterms(c, o_w)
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


class System:
    """Preprocessing, query, both answers and reconstruction, evaluated on a set of executions (i, z, x)."""

    def __init__(self, N, alpha, a, kappa):
        self.N, self.alpha, self.a, self.kappa = N, alpha, a, kappa
        self.om, self.A = 1 << kappa, 1 << alpha
        self.pc = build_preprocess(N, alpha, a, kappa)
        self.qc = build_query(alpha)
        self.an = {j: build_answer(j, N, alpha, a, kappa) for j in (1, 2)}
        self.rc = build_reconstruct(N, alpha, kappa)
        self.nblocks = sum(L for (_, _, _, _, _, L) in layout(N, alpha, a))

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
                assert covered == mask, ("read address out of range", rid)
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
                got, _ = sysm.run(which, {g: rep})
                if got == base:
                    found.append((which, g, rep))
    return found


def confirm_findings(sysm, execs, findings):
    """The subset of `findings` that still change no output on the executions `execs`."""
    sysm.prepare(execs)
    base, _ = sysm.run()
    return [(which, g, rep) for (which, g, rep) in findings if sysm.run(which, {g: rep})[0] == base]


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


def targeted_inputs(a, rng, reps=2):
    """Group inputs x for a >= 5 (where 2^k is too many): for each side and every reachable (j, i), x whose side has
    its j-th one at side position i (from the left on the left side, from the right on the right side): the j - 1
    earlier ones packed at the start or contiguous before i with nothing else, and `reps` random completions with
    |y| <= h; each with |x| <= h (flip = 0, y = x) and complemented (flip = 1, y = ~x)."""
    k, h = (1 << a) - 1, (1 << (a - 1)) - 1
    out = []
    L = list(range(0, h + 1))
    Rr = list(range(k - 1, h, -1))
    for side in (0, 1):
        seq = L if side == 0 else Rr
        other = Rr if side == 0 else L
        for j in range(1, h + 1):
            for i in range(j - 1, len(seq)):
                cands = [seq[:j - 1] + [seq[i]], seq[i - j + 1:i + 1]]
                for _ in range(reps):
                    ones = rng.sample(seq[:i], j - 1) + [seq[i]]
                    ones += rng.sample(other, min(rng.randint(0, h - j), len(other)))
                    extra = h - len(ones)
                    if extra > 0 and i + 1 < len(seq):
                        ones += rng.sample(seq[i + 1:], rng.randint(0, min(extra, len(seq) - i - 1)))
                    cands.append(ones)
                for ones in cands:
                    x = sum(1 << q for q in set(ones))
                    out += [x, x ^ ((1 << k) - 1)]
    return out


def logic_check(avals=(3, 4, 5, 6, 7), samples=3000):
    """For each a: (1) the address logic of one group, built with and without slot enables, has exactly
    logic_gates(a, .) gates; (2) on every x (a <= 4) or on `samples` random x of every weight class (a >= 5) its
    outputs describe the read multiset of proof.md section 3.2: slot 0 selects P iff |x| >= h + 1, the occupied
    slots select pairwise different positions, exactly the ones of y = x xor [|x| >= h + 1], each slot's enable is
    set iff it is occupied, and an empty slot has index 0 (offset 0 = D); (3) no live gate is equivalent, on these x,
    to a constant or to another existing non-descendant wire or its negation. For a >= 5 the x are random, of every
    weight, and targeted_inputs() (every reachable position of every rank on each side). Returns the number of x."""
    rng = random.Random(99)
    checked = 0
    for a in avals:
        k, h = (1 << a) - 1, (1 << (a - 1)) - 1
        for with_sel in (False, True):
            c = Circuit()
            xin = [c.input() for _ in range(k)]
            flip, sel, idx = group_logic(c, [lit(w) for w in xin], a, with_sel)
            outs = [flip[0]] + [l[0] for row in idx for l in row if l is not None]
            outs += [l[0] for l in sel] if with_sel else []
            assert c.size(outs) == logic_gates(a, not with_sel), ("logic count", a, with_sel)
            if a <= 4:
                xs = list(range(1 << k))
            else:
                xs = [rng.getrandbits(k) for _ in range(samples if a <= 6 else samples // 3)] + \
                    targeted_inputs(a, rng, 2 if a <= 6 else 1)
                for wgt in range(k + 1):
                    for _ in range(8):
                        xs.append(sum(1 << i for i in rng.sample(range(k), wgt)))
            E = len(xs)
            mask = (1 << E) - 1
            val = {}
            for i, w in enumerate(xin):
                col = 0
                for e, xv in enumerate(xs):
                    if (xv >> i) & 1:
                        col |= 1 << e
                val[w] = col
            evaluate(c, val, mask)
            # no live gate equals a constant or another existing non-descendant wire (or its negation) on these x
            # (exhaustive for a <= 4)
            eq = equiv_findings({"L": (c, _live(c, outs) | set(xin), val)}, mask)
            assert not eq, ("logic: equivalent wire", a, with_sel, eq[:5])
            fcol = lval(val, flip, mask)
            icols = [[None if l is None else lval(val, l, mask) for l in row] for row in idx]
            scols = [lval(val, l, mask) for l in sel] if with_sel else None
            for e, xv in enumerate(xs):
                f = (fcol >> e) & 1
                assert f == (bin(xv).count("1") >= h + 1)
                yv = xv ^ (((1 << k) - 1) if f else 0)
                got = []
                for jj in range(h):
                    p = sum(1 << b for b, col in enumerate(icols[jj]) if col is not None and (col >> e) & 1)
                    if with_sel:
                        assert ((scols[jj] >> e) & 1) == (p != 0), ("enable", a, xv, jj)
                    if p:
                        got.append(p - 1)
                assert len(got) == len(set(got)) and sorted(got) == [i for i in range(k) if (yv >> i) & 1], \
                    ("compaction", a, xv, got)
            checked += E
    return checked


# ------------------------------------------------------------------------------------------- small-case test
SMALL_CASES = [            # (N, alpha, a, kappa)
    (8, 3, 3, 1), (10, 3, 3, 1), (11, 3, 3, 1), (13, 3, 3, 1), (14, 3, 3, 1), (15, 3, 3, 1), (16, 3, 3, 1),
    (24, 3, 3, 1), (8, 3, 3, 2), (16, 4, 4, 1), (80, 6, 3, 1),
]


def simulate_reads(N, alpha, a, kappa):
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
        c, qw, al, reads = build_answer(j, N, alpha, a, kappa)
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
        # every bit of every block read feeds an XOR gate or an answer output, so U_j = omega * (distinct blocks)
        res[j] = {"R": len(reads), "B": Bmax, "U": om * Bmax}
    return res


def small_case_test(cases=SMALL_CASES, verbose=False):
    rng = random.Random(20261231)
    checked = 0
    for (N, alpha, a, kappa) in cases:
        assert params_ok(N, alpha, a), (N, alpha, a)
        cf = closed_form(N, alpha, a, kappa)
        sysm = System(N, alpha, a, kappa)
        om, A = 1 << kappa, 1 << alpha
        n0 = om * N
        # 1. gate counts and message lengths of the built circuits equal the closed forms
        cp, _, ds = sysm.pc
        sv1 = cf["servers"][0]
        assert len(ds) == sv1["S"] and cp.size([l[0] for l in ds]) == sv1["GP"], ("GP", N, alpha, a)
        c, s_w, z_w, q1, q2 = sysm.qc
        assert c.size([l[0] for l in q2]) == cf["GQ"] and len(q1) == len(q2) == sv1["Cq"], ("GQ", N, alpha)
        for j in (1, 2):
            cj, _, al, reads = sysm.an[j]
            sv = cf["servers"][j - 1]
            assert cj.size([l[0] for l in al]) == sv["GA"], ("GA", j, N, alpha, a, cj.size([l[0] for l in al]),
                                                             sv["GA"])
            assert len(reads) == sv["R"] and len(al) == sv["Ca"], ("R/Ca", j)
        cr, _, _, _, _, out = sysm.rc
        assert cr.size([out[0]]) == cf["GR"], ("GR", N, alpha, kappa)
        # 2. read nodes, worst-case distinct blocks and used bits
        sim = simulate_reads(N, alpha, a, kappa)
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
        assert outs[-1] == want, ("correctness", N, alpha, a, kappa)
        checked += len(execs)
        if A > 16:
            # the multi-group instance (A = 64) is checked for counts, reads and correctness only (steps 1-4);
            # the scans of steps 5-6 run on the instances with A <= 16 and, for the group logic with enables,
            # in logic_check()
            continue
        # 5. single-gate ODC scan over all circuits (testing a subset of executions can only over-report)
        sdb = [0, (1 << n0) - 1] + [rng.getrandbits(n0) for _ in range(10)]
        if A <= 8:
            sco = list(range(1 << (A - 1)))
        else:
            # every pattern of a group's k bits (repeated in every group) when k <= 7, plus random coin strings
            k = (1 << a) - 1
            pats = []
            if k <= 7:
                for v in range(1 << k):
                    pats.append(sum(v << (g * k) for g in range((A - 1) // k)) | (rng.getrandbits(A - 1) >> (
                        ((A - 1) // k) * k) << (((A - 1) // k) * k)))
            else:
                # coin strings whose groups have weight h - 1 .. h + 2 (the majority / compaction boundary)
                h = (k - 1) // 2
                for _ in range(48):
                    v = 0
                    for g in range((A - 1) // k):
                        ones = rng.sample(range(k), rng.choice((h - 1, h, h + 1, h + 2)))
                        v |= sum(1 << (g * k + i) for i in ones)
                    pats.append(v)
            sco = [0, (1 << (A - 1)) - 1] + pats + [rng.getrandbits(A - 1) for _ in range(40)]
        if A <= 8:
            sub = [(i, zz, x) for x in sdb for i in range(n0) for zz in sco]
        elif A <= 16:
            # the zero, all-ones and 4 random databases
            sub = [(i, zz, x) for x in sdb[:6] for i in range(n0) for zz in sco]
        else:
            # larger instances (A = 64): the first, last and 6 random indices, the zero, all-ones and one random DB
            ii = sorted({0, n0 - 1} | set(rng.sample(range(n0), 6)))
            sub = [(i, zz, x) for x in sdb[:3] for i in ii for zz in sco]
        t0 = time.time()
        f = odc_findings(sysm, sub)
        if os.environ.get("DEPIR_TIMING"):
            print("odc", N, alpha, a, kappa, len(sub), round(time.time() - t0, 1), file=sys.stderr)
        if f and A - 1 <= 15:
            # re-test each flagged replacement on EVERY coin string (all 2^(A-1) queries of server 1), for the
            # first and last index and 10 random databases: a replacement is harmless only if it changes no
            # output on any execution, so adding executions can only remove false flags
            ext = [(i, zz, x) for x in [rng.getrandbits(n0) for _ in range(10)] for i in (0, n0 - 1)
                   for zz in range(1 << (A - 1))]
            f = confirm_findings(sysm, ext, f)
        elif f:
            # A = 64: re-test each flagged replacement on every index, the same coin strings and 10 random DBs
            ext = [(i, zz, x) for x in [rng.getrandbits(n0) for _ in range(3)] for i in range(n0)
                   for zz in sco[:2] + pats[::8] + sco[-4:]]
            f = confirm_findings(sysm, ext, f)
        assert not f, ("odc", N, alpha, a, kappa, f[:5])
        # 6. equivalent wires (any existing non-descendant wire or its negation) and static duplicate reads
        eq, dup = system_scans(sysm, sub)
        if eq or dup:
            ext = [(i, zz, x) for x in [rng.getrandbits(n0) for _ in range(30)] for i in range(n0)
                   for zz in (range(1 << (A - 1)) if A <= 8 else sco + [rng.getrandbits(A - 1) for _ in range(300)])]
            eq2, dup2 = system_scans(sysm, ext)
            eq = [f_ for f_ in eq if f_ in eq2]
            dup = [d_ for d_ in dup if d_ in dup2]
        assert not eq and not dup, ("equivalent wire / duplicate read", N, alpha, a, kappa, eq[:5], dup[:5])
        if verbose:
            print("ok", (N, alpha, a, kappa), "R1", cf["servers"][0]["R"], "GA1", cf["servers"][0]["GA"],
                  "execs", len(execs), flush=True)
    return checked


# --------------------------------------------------------------------------------------------- native points
PARAMS = [(10 ** 18 // W, 30, 10)]      # N = 30,517,578,125,000 blocks (n0 = 10^18), alpha = 30, a = 10 (k = 1023)


def native_points():
    return [point(N, al, a) for N, al, a in PARAMS]


def _pid(p):
    return "par%da%da%d" % (p["params"]["N"], p["params"]["alpha"], p["params"]["a"])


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
        lchecked = logic_check()
        print(_json.dumps({"mode": "small_case_test", "passed": True, "checked": checked,
                           "logic_checked": lchecked, "cases": [list(c) for c in SMALL_CASES]}))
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
        res = {"mode": "size", "k": k, "count": len(out), "pts": out}
        if k == 18:
            res["candidate"] = {"conversion": {"kind": "pad", "x": out[0]["id"], "y": "", "a": "1", "b": "1"},
                                "scores": {kk: str(v) for kk, v in scores(native_points()[0]).items()}}
        print(_json.dumps(res))
    else:
        raise ValueError("unknown mode: %r" % (mode,))


if __name__ == "__main__":
    _yukon_entrypoint()
