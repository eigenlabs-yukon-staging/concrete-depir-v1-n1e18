"""Cost script: two-server cube PIR (CGKS covering-code scheme) with cancelling default reads (rules.md rev 6.4).

Standard library only, exact integers, deterministic.

The scheme (proof.md) views the database as a cube [l1] x [l2] x [l3] of bits, x[i1, i2, i3] = x_i for
i = i1 + l1 (i2 + l2 i3), stored verbatim: block (c, i2, i3) = block number (i3 l2 + i2) c1 + c holds the w = 2^kappa
bits x[c w + o, i2, i3], o < w (l1 = c1 w). Each server receives three subsets T1, T2, T3 of the coordinate ranges
(the second server's sets differ from the first one's exactly in the wanted coordinates) and returns, for every
value v of each coordinate, the XOR of the database over {v} x T2 x T3, T1 x {v} x T3 and T1 x T2 x {v}: l1 + l2 + l3
bits. The client XORs the six bits at the wanted coordinates (the 8-server cube identity of
Chor-Goldreich-Kushilevitz-Sudan, each server simulating its Hamming ball of radius 1). T2 and T3 are sent with
element 0 implicit; the selections by T2 and T3 are done by read addresses (cancelling default reads), the one by T1
by AND gates. Every cost of the theorem is a closed form in (kappa, gamma, beta, lam) evaluated by `closed_form()`;
`small_case_test()` builds all circuits on small instances and checks counts, correctness, privacy and
irredundancy.

Theorem parameters: integers kappa >= 1, gamma >= 0, beta >= 1, lam >= 1; w = 2^kappa (the listed
point: kappa = 15), c1 = 2^gamma, l1 = c1 w, l2 = 2^beta, l3 = 2^lam, n0 = l1 l2 l3, N = c1 l2 l3 blocks.
"""
import random
from functools import lru_cache

W = 32768
KAPPA = 15

ZERO, ONE = -1, -2


@lru_cache(maxsize=None)
def Dec(d):
    """Gates of the full minterm decoder on d variables (literals free, negations absorbed)."""
    if d <= 1:
        return 0
    return (1 << d) + Dec(d // 2) + Dec(d - d // 2)


def bits_for(v):
    """Number of wires of an index ranging over [0, v)."""
    return max(1, (v - 1).bit_length())


def dims(kappa, gamma, beta, lam):
    om = 1 << kappa
    c1 = 1 << gamma
    l1 = c1 * om
    l2 = 1 << beta
    l3 = 1 << lam
    return om, c1, l1, l2, l3


def GQ_dim_full(b):
    """Query gates of a coordinate with 2^b values, all positions explicit (q2_v = z_v xor [i = v], v < 2^b)."""
    if b == 1:
        return 2                            # q2_v = z_v xor [i = v]: the minterms are the literals ~i, i
    return 2 * (1 << b) + Dec(b // 2) + Dec(b - b // 2)


def GQ_dim_implicit(b):
    """Query gates of a coordinate with 2^b values, position 0 implicit (q2_v = z_v xor [i = v], 1 <= v < 2^b):
    2^b - 1 top ANDs and 2^b - 1 XORs plus the two half decoders; for b = 1 one XOR (the minterm is the wire)."""
    if b == 1:
        return 1
    return 2 * ((1 << b) - 1) + Dec(b // 2) + Dec(b - b // 2)


def closed_form(kappa, gamma, beta, lam):
    om, c1, l1, l2, l3 = dims(kappa, gamma, beta, lam)
    assert kappa >= 1 and gamma >= 0 and beta >= 1 and lam >= 1
    N = c1 * l2 * l3
    n0 = om * N
    # server 1 (extra default read per row of each pass), server 2
    R1 = c1 * l3 * l2 + c1 * l2 * l3 - c1          # pass V reuses pass Y's constant read of block (c, 0, 0)
    R2 = c1 * l3 * (l2 - 1) + c1 * l2 * (l3 - 1)
    small = l1 * (2 * l3 - 1) + l3 * (2 * l1 - 1) + l2 * (2 * l1 - 1) + (l3 - 2)
    GA1 = om * (c1 * l3 * (l2 - 1) + c1 * l2 * (l3 - 1)) + small
    GA2 = om * (c1 * l3 * (l2 - 2) + c1 * l2 * (l3 - 2)) + small
    Cq = l1 + (l2 - 1) + (l3 - 1)
    Ca = l1 + l2 + l3
    s1 = {"S": n0, "R": R1, "B": N, "U": n0, "GA": GA1, "GP": 0, "Cq": Cq, "Ca": Ca}
    s2 = {"S": n0, "R": R2, "B": N, "U": n0, "GA": GA2, "GP": 0, "Cq": Cq, "Ca": Ca}
    GQ = GQ_dim_full(kappa + gamma) + GQ_dim_implicit(beta) + GQ_dim_implicit(lam)
    GR = (l1 + l2 + l3) + 3 * (l1 - 1) + 3 * (l2 - 1) + 3 * (l3 - 1) + 2
    return {"n0": n0, "params": {"kappa": kappa, "gamma": gamma, "beta": beta, "lam": lam},
            "servers": [s1, s2], "GQ": GQ, "GR": GR, "kc": "perfect", "kp": "perfect"}


def point(gamma, beta, lam):
    return closed_form(KAPPA, gamma, beta, lam)


def scores(p):
    s = p["servers"]
    return {"W": max(W * x["R"] + x["GA"] for x in s), "S": max(x["S"] for x in s),
            "C": max(x["Cq"] + x["Ca"] for x in s), "L": p["GQ"] + p["GR"],
            "P": max(x["S"] + x["GP"] for x in s)}


# ------------------------------------------------------------------------------------------------ circuits
class Circuit:
    """Gate-level builder. A gate is any 2-input Boolean function (table bit 2x+y = f(x, y)), cost 1.
    Literals (wire, negated) let negations be absorbed into the consuming gate's table."""

    def __init__(self):
        self.nodes = []
        self.memo = {}

    def input(self):
        self.nodes.append(("in",))
        return len(self.nodes) - 1

    def read_bit(self, info):
        self.nodes.append(("read",) + tuple(info))
        return len(self.nodes) - 1

    def gate(self, table, la, lb):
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
            elif nd[0] == "read" and nd[2] is not None:
                st.append(nd[2])
        return sum(1 for v in seen if self.nodes[v][0] == "g")


def lit(w):
    return (w, 0)


def minterms(c, bits, m=None):
    """Minterms [bits == v] for v = 0..m (default: all 2^d), as literals (None for d = 0: the constant 1).
    d = 1: the literals ~b0, b0 (no gate); d >= 2: split l = floor(d/2) low wires, minterm v = AND(high minterm
    v >> l, low minterm v mod 2^l), the sub-decoders restricted to the values needed."""
    d = len(bits)
    if m is None:
        m = (1 << d) - 1
    if d == 0:
        return [None]
    if d == 1:
        b = bits[0]
        return [(b[0], b[1] ^ 1), b][:m + 1]
    l = d // 2
    lo = minterms(c, bits[:l], min(m, (1 << l) - 1))
    hi = minterms(c, bits[l:], m >> l)
    return [c.AND(hi[v >> l], lo[v & ((1 << l) - 1)]) for v in range(m + 1)]


def mux_tree(c, items, sel):
    """Reference multiplexer tree (checkers/reference_circuits.build_mux_tree): adjacent pairs at each level,
    selected by sel[level] (LSB first), an odd last item passes up; 3 gates per multiplexer."""
    level = 0
    while len(items) > 1:
        nxt = [c.MUX(sel[level], items[k], items[k + 1]) for k in range(0, len(items) - 1, 2)]
        if len(items) % 2:
            nxt.append(items[-1])
        items, level = nxt, level + 1
    return items[0]


def build_query(kappa, gamma, beta, lam):
    """Inputs: index fields i1 (kappa + gamma wires: o then c), i2 (beta wires), i3 (lam wires); coins
    z1 (l1), z2 (positions 1..l2-1), z3 (positions 1..l3-1). Outputs q1 = coins, q2 = coins xor the wanted
    positions (position 0 of coordinates 2 and 3 is not sent)."""
    om, c1, l1, l2, l3 = dims(kappa, gamma, beta, lam)
    c = Circuit()
    i1 = [c.input() for _ in range(kappa + gamma)]
    i2 = [c.input() for _ in range(beta)]
    i3 = [c.input() for _ in range(lam)]
    z1 = [c.input() for _ in range(l1)]
    z2 = [c.input() for _ in range(l2 - 1)]
    z3 = [c.input() for _ in range(l3 - 1)]
    q2 = []
    # coordinate 1: full decoder of i1 (two halves + top AND per value)
    b1 = kappa + gamma
    h = b1 // 2
    lo, hi = minterms_w(c, i1[:h]), minterms_w(c, i1[h:])
    for v in range(l1):
        e = combine(c, hi[v >> h], lo[v & ((1 << h) - 1)])
        q2.append(c.XOR(lit(z1[v]), e))
    for (ib, zz, l) in ((i2, z2, l2), (i3, z3, l3)):
        b = len(ib)
        h = b // 2
        lo, hi = minterms_w(c, ib[:h]), minterms_w(c, ib[h:])
        for v in range(1, l):
            e = combine(c, hi[v >> h], lo[v & ((1 << h) - 1)])
            q2.append(c.XOR(lit(zz[v - 1]), e))
    q1 = [lit(w) for w in z1 + z2 + z3]
    return c, (i1, i2, i3), (z1, z2, z3), q1, q2


def minterms_w(c, wires, m=None):
    return minterms(c, [lit(w) for w in wires], m)


def combine(c, a, b):
    """AND of two minterm literals (None = the constant 1)."""
    if a is None:
        return b
    if b is None:
        return a
    return c.AND(a, b)


def build_answer(j, kappa, gamma, beta, lam):
    """Server j's answer circuit. Inputs: s1 (l1 wires), s2 (positions 1..l2-1), s3 (positions 1..l3-1).
    Pass Y (coordinate 2 by addresses): for every chunk c and i3, slot i2 in [1, l2) reads block (c, s2_i2 i2, i3),
    server 1 also reads block (c, 0, i3); Y[c, i3] = XOR of the slots. Pass V (coordinate 3): for every c and i2,
    slot i3 in [1, l3) reads block (c, i2, s3_i3 i3), server 1 also block (c, i2, 0); V[c, i2] = XOR.
    t3_0 = parity of s3 (complemented for server 1), t3_v = s3_v. Outputs (LSB-first coordinate order):
      b1[c w + o] = XOR_{i3} (t3_i3 AND Y[c, i3]_o)
      b2[i2]      = XOR_{c, o} (s1[c w + o] AND V[c, i2]_o)
      b3[i3]      = XOR_{c, o} (s1[c w + o] AND Y[c, i3]_o).
    Block (c, i2, i3) is block number (i3 l2 + i2) c1 + c. Returns (circuit, (s1, s2, s3), outputs, reads)."""
    om, c1, l1, l2, l3 = dims(kappa, gamma, beta, lam)
    c = Circuit()
    s1 = [c.input() for _ in range(l1)]
    s2 = [None] + [c.input() for _ in range(l2 - 1)]
    s3 = [None] + [c.input() for _ in range(l3 - 1)]
    reads = []

    def blk(cc, i2, i3):
        return (i3 * l2 + i2) * c1 + cc

    def read(base, selw, delta):
        rid = len(reads)
        reads.append((base, selw, delta))
        return [lit(c.read_bit((rid, selw, b))) for b in range(om)]

    def xor_blocks(blocks):
        acc = blocks[0]
        for bl in blocks[1:]:
            acc = [c.XOR(x, y) for x, y in zip(acc, bl)]
        return acc
    Y = {}
    ydef = {}
    for i3 in range(l3):
        for cc in range(c1):
            bl = []
            if j == 1:
                bl.append(read(blk(cc, 0, i3), None, 0))
                ydef[(cc, i3)] = bl[0]
            for i2 in range(1, l2):
                bl.append(read(blk(cc, 0, i3), s2[i2], i2 * c1))
            Y[(cc, i3)] = xor_blocks(bl)
    V = {}
    for i2 in range(l2):
        for cc in range(c1):
            bl = []
            if j == 1:
                # the constant default read of block (c, i2, 0); for i2 = 0 that block is the pass-Y default read of
                # (c, i3 = 0), whose output is reused (no second read node of the same block)
                bl.append(read(blk(cc, i2, 0), None, 0) if i2 > 0 else ydef[(cc, 0)])
            for i3 in range(1, l3):
                bl.append(read(blk(cc, i2, 0), s3[i3], i3 * l2 * c1))
            V[(cc, i2)] = xor_blocks(bl)
    # t3_0 = [0 in T3]: server 1 reads D_3 = block (c, i2, 0) once per zero of s3 plus once, server 2 once per zero;
    # l3 is even, so [0 in T3] = parity(s3) for server 1 and its complement for server 2
    par = lit(s3[1])
    for v in range(2, l3):
        par = c.XOR(par, lit(s3[v]))
    neg = 0 if j == 1 else 1
    t3 = [(par[0], par[1] ^ neg)] + [lit(s3[v]) for v in range(1, l3)]
    out = []
    for cc in range(c1):
        for o in range(om):
            acc = None
            for i3 in range(l3):
                t = c.AND(t3[i3], Y[(cc, i3)][o])
                acc = t if acc is None else c.XOR(acc, t)
            out.append(acc)
    for i2 in range(l2):
        acc = None
        for cc in range(c1):
            for o in range(om):
                t = c.AND(lit(s1[cc * om + o]), V[(cc, i2)][o])
                acc = t if acc is None else c.XOR(acc, t)
        out.append(acc)
    for i3 in range(l3):
        acc = None
        for cc in range(c1):
            for o in range(om):
                t = c.AND(lit(s1[cc * om + o]), Y[(cc, i3)][o])
                acc = t if acc is None else c.XOR(acc, t)
        out.append(acc)
    return c, (s1, s2[1:], s3[1:]), out, reads


def build_reconstruct(kappa, gamma, beta, lam):
    """Inputs: index fields i1, i2, i3 and the answers a1, a2 (l1 + l2 + l3 wires each). For each coordinate d:
    the bitwise XOR of the two answers' parts (l_d gates) and a reference multiplexer tree selected by i_d
    (3 (l_d - 1) gates); the three selected bits are XORed (2 gates)."""
    om, c1, l1, l2, l3 = dims(kappa, gamma, beta, lam)
    c = Circuit()
    i1 = [c.input() for _ in range(kappa + gamma)]
    i2 = [c.input() for _ in range(beta)]
    i3 = [c.input() for _ in range(lam)]
    tot = l1 + l2 + l3
    a1 = [c.input() for _ in range(tot)]
    a2 = [c.input() for _ in range(tot)]
    d = [c.XOR(lit(x), lit(y)) for x, y in zip(a1, a2)]
    y1 = mux_tree(c, d[:l1], [lit(w) for w in i1])
    y2 = mux_tree(c, d[l1:l1 + l2], [lit(w) for w in i2])
    y3 = mux_tree(c, d[l1 + l2:], [lit(w) for w in i3])
    out = c.XOR(c.XOR(y1, y2), y3)
    return c, (i1, i2, i3), a1, a2, out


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
    for k, nd in enumerate(c.nodes):
        if nd[0] == "g":
            if override and k in override:
                kind, pl = override[k]
                if kind == "const":
                    val[k] = mask if pl else 0
                else:
                    val[k] = lval(val, pl, mask)
            else:
                val[k] = eval_g(nd[1], val[nd[2]], val[nd[3]], mask)
        elif nd[0] == "read":
            val[k] = read_fn(nd, val)
    return val


def cols_of(values, width, E):
    nbytes = (E + 7) // 8
    bufs = [bytearray(nbytes) for _ in range(width)]
    for e, v in enumerate(values):
        byte, bit = e >> 3, 1 << (e & 7)
        while v:
            low = v & -v
            bufs[low.bit_length() - 1][byte] |= bit
            v ^= low
    return [int.from_bytes(bytes(b), "little") for b in bufs]


class System:
    """Query, both answers and reconstruction on a set of executions (i, z, x); z packs z1 | z2 | z3."""

    def __init__(self, kappa, gamma, beta, lam):
        self.p = (kappa, gamma, beta, lam)
        self.om, self.c1, self.l1, self.l2, self.l3 = dims(kappa, gamma, beta, lam)
        self.kappa, self.gamma, self.beta = kappa, gamma, beta
        self.n0 = self.l1 * self.l2 * self.l3
        self.qc = build_query(*self.p)
        self.an = {j: build_answer(j, *self.p) for j in (1, 2)}
        self.rc = build_reconstruct(*self.p)
        self.nq = self.l1 + self.l2 - 1 + self.l3 - 1

    def index_fields(self, i):
        i1 = i % self.l1
        i2 = (i // self.l1) % self.l2
        i3 = i // (self.l1 * self.l2)
        return i1, i2, i3

    def prepare(self, execs):
        E = len(execs)
        mask = (1 << E) - 1
        f = [self.index_fields(ex[0]) for ex in execs]
        b1, b2, b3 = self.kappa + self.gamma, self.beta, self.p[3]
        icols = (cols_of([t[0] for t in f], b1, E), cols_of([t[1] for t in f], b2, E),
                 cols_of([t[2] for t in f], b3, E))
        zcol = cols_of([ex[1] for ex in execs], self.nq, E)
        xcol = cols_of([ex[2] for ex in execs], self.n0, E)
        want = 0
        for e, ex in enumerate(execs):
            if (ex[2] >> ex[0]) & 1:
                want |= 1 << e
        self.cache = (mask, icols, zcol, xcol, want)
        self.vals, self.readsel = {}, {}
        if hasattr(self, "base"):
            del self.base

    def stage_query(self, override=None):
        mask, icols, zcol, xcol, want = self.cache
        c, iw, zw, q1, q2 = self.qc
        val = {}
        for d in range(3):
            for k, w in enumerate(iw[d]):
                val[w] = icols[d][k]
        allz = zw[0] + zw[1] + zw[2]
        for k, w in enumerate(allz):
            val[w] = zcol[k]
        evaluate(c, val, mask, override=override)
        if override is None:
            self.vals["Q"] = val
        return {1: [lval(val, l, mask) for l in q1], 2: [lval(val, l, mask) for l in q2]}

    def stage_answer(self, j, Qj, override=None):
        om = self.om
        mask, icols, zcol, xcol, want = self.cache
        cj, (s1, s2, s3), out, reads = self.an[j]
        allin = s1 + s2 + s3
        vj = {w: Qj[k] for k, w in enumerate(allin)}

        sel = {}

        def read_fn(nd, v):
            _, rid, selw, b = nd
            base, _, delta = reads[rid]
            x0 = xcol[base * om + b]
            if selw is None:
                sel[rid] = ((base, mask),)
                return x0
            qq = v[selw]
            sel[rid] = tuple(s_ for s_ in ((base, ~qq & mask), (base + delta, qq)) if s_[1])
            return (qq & xcol[(base + delta) * om + b]) | (~qq & mask & x0)
        evaluate(cj, vj, mask, read_fn, override=override)
        if override is None:
            self.vals[j] = vj
            self.readsel[j] = sel
        return [lval(vj, l, mask) for l in out]

    def stage_recon(self, ans, override=None):
        mask, icols, zcol, xcol, want = self.cache
        cr, iw, a1, a2, out = self.rc
        vr = {}
        for d in range(3):
            for k, w in enumerate(iw[d]):
                vr[w] = icols[d][k]
        for k in range(len(a1)):
            vr[a1[k]] = ans[1][k]
            vr[a2[k]] = ans[2][k]
        evaluate(cr, vr, mask, override=override)
        if override is None:
            self.vals["R"] = vr
        return lval(vr, out, mask)

    def run(self, which=None, override=None):
        if which is None or not hasattr(self, "base"):
            Q = self.stage_query()
            ans = {j: self.stage_answer(j, Q[j]) for j in (1, 2)}
            self.base = (Q, ans)
        Q, ans = self.base
        if which == "Q":
            Q = self.stage_query(override)
            ans = {j: self.stage_answer(j, Q[j]) for j in (1, 2)}
        elif which in (1, 2):
            ans = dict(ans)
            ans[which] = self.stage_answer(which, Q[which], override)
        out = self.stage_recon(ans, override if which == "R" else None)
        return Q[1] + Q[2] + ans[1] + ans[2] + [out], self.cache[4]

    def circuits(self):
        return {"Q": (self.qc[0], self.qc[3] + self.qc[4]), 1: (self.an[1][0], self.an[1][2]),
                2: (self.an[2][0], self.an[2][2]), "R": (self.rc[0], [self.rc[4]])}


def odc_findings(sysm, execs):
    """Single-gate replacements {0, 1, a, ~a, b, ~b} that leave every output unchanged on every given execution."""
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
            nd = c.nodes[v]
            if nd[0] == "g":
                st += [nd[2], nd[3]]
            elif nd[0] == "read" and nd[2] is not None:
                st.append(nd[2])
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
    sysm.prepare(execs)
    base, _ = sysm.run()
    return [(w, g, r) for (w, g, r) in findings if sysm.run(w, {g: r})[0] == base]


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
        elif nd[0] == "read" and nd[2] is not None:
            st.append(nd[2])
    return live


def _descendants(c, g, live):
    fan = {}
    for v in live:
        nd = c.nodes[v]
        srcs = [nd[2], nd[3]] if nd[0] == "g" else ([nd[2]] if nd[0] == "read" and nd[2] is not None else [])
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


def simulate_reads(kappa, gamma, beta, lam):
    """R_j and worst-case distinct blocks B_j (every query enumerated when the query has <= 14 bits, otherwise
    the all-ones query, which reads every block of both passes... at most N distinct blocks exist)."""
    om, c1, l1, l2, l3 = dims(kappa, gamma, beta, lam)
    res = {}
    for j in (1, 2):
        c, (s1, s2, s3), out, reads = build_answer(j, kappa, gamma, beta, lam)
        nq2 = len(s2) + len(s3)
        Bmax = 0
        qs = range(1 << nq2) if nq2 <= 14 else [(1 << nq2) - 1]
        pos = {w: k for k, w in enumerate(s2 + s3)}
        for q in qs:
            blocks = set()
            for (base, selw, delta) in reads:
                if selw is None or not (q >> pos[selw]) & 1:
                    blocks.add(base)
                else:
                    blocks.add(base + delta)
            Bmax = max(Bmax, len(blocks))
        res[j] = {"R": len(reads), "B": Bmax, "U": om * Bmax}
    return res


SMALL_CASES = [            # (kappa, gamma, beta, lam)
    (1, 0, 1, 1), (1, 1, 1, 1), (1, 0, 1, 2), (2, 0, 1, 2), (1, 1, 2, 1), (1, 0, 2, 2), (2, 1, 1, 2),
    (1, 2, 1, 1), (3, 0, 1, 1), (1, 0, 3, 1), (1, 0, 1, 3), (2, 0, 2, 2), (1, 1, 2, 2),
]


def small_case_test(cases=SMALL_CASES, verbose=False):
    rng = random.Random(20261231)
    checked = 0
    for p in cases:
        cf = closed_form(*p)
        sysm = System(*p)
        om, c1, l1, l2, l3 = dims(*p)
        n0 = sysm.n0
        nq = sysm.nq
        # 1. gate counts, message lengths
        c, iw, zw, q1, q2 = sysm.qc
        assert c.size([l[0] for l in q2]) == cf["GQ"], ("GQ", p, c.size([l[0] for l in q2]), cf["GQ"])
        for j in (1, 2):
            cj, ins, out, reads = sysm.an[j]
            sv = cf["servers"][j - 1]
            assert cj.size([l[0] for l in out]) == sv["GA"], ("GA", j, p, cj.size([l[0] for l in out]), sv["GA"])
            assert len(reads) == sv["R"] and len(out) == sv["Ca"] and len(q1) == sv["Cq"], ("R/C", j, p)
        cr, _, _, _, out = sysm.rc
        assert cr.size([out[0]]) == cf["GR"], ("GR", p, cr.size([out[0]]), cf["GR"])
        # 2. read counts, distinct blocks, used bits
        sim = simulate_reads(*p)
        for j in (1, 2):
            sv = cf["servers"][j - 1]
            assert sim[j]["R"] == sv["R"] and sim[j]["B"] <= sv["B"] and sim[j]["U"] <= sv["U"], ("RBU", j, p, sim)
        # 3. privacy: q1 = z; q2 takes each value once over the coins (nq <= 10)
        if nq <= 10:
            zs = list(range(1 << nq))
            execs = [(i, zz, 0) for i in range(n0) for zz in zs]
            sysm.prepare(execs)
            outs, _ = sysm.run()
            for i in range(n0):
                seen = set()
                for t, zz in enumerate(zs):
                    e = i * len(zs) + t
                    assert sum(((outs[k] >> e) & 1) << k for k in range(nq)) == zz
                    seen.add(sum(((outs[nq + k] >> e) & 1) << k for k in range(nq)))
                assert len(seen) == len(zs), ("privacy", p, i)
            checked += len(execs)
        # 4. correctness: zero, unit and random databases, every index, all coins (nq <= 6) or 16 coin strings
        dbs = [0] + [1 << b for b in range(n0)] + [rng.getrandbits(n0) for _ in range(6)]
        coins = list(range(1 << nq)) if nq <= 6 else [0, (1 << nq) - 1] + [rng.getrandbits(nq) for _ in range(14)]
        execs = [(i, zz, x) for x in dbs for i in range(n0) for zz in coins]
        sysm.prepare(execs)
        outs, want = sysm.run()
        assert outs[-1] == want, ("correctness", p)
        checked += len(execs)
        # 5. single-gate ODC scan (a sample of executions can only over-report), flagged ones re-tested
        sdb = [0, (1 << n0) - 1] + [rng.getrandbits(n0) for _ in range(8)]
        sco = list(range(1 << nq)) if nq <= 6 else [0, (1 << nq) - 1] + [rng.getrandbits(nq) for _ in range(24)]
        sub = [(i, zz, x) for x in sdb for i in range(n0) for zz in sco]
        f = odc_findings(sysm, sub)
        if f:
            ext = [(i, zz, x) for x in [rng.getrandbits(n0) for _ in range(12)] for i in range(n0)
                   for zz in ([rng.getrandbits(nq) for _ in range(64)] if nq > 6 else range(1 << nq))]
            f = confirm_findings(sysm, ext, f)
        assert not f, ("odc", p, f[:5])
        # 6. equivalent wires (any existing non-descendant wire or its negation) and static duplicate reads
        eq, dup = system_scans(sysm, sub)
        if eq or dup:
            ext = [(i, zz, x) for x in [rng.getrandbits(n0) for _ in range(30)] for i in range(n0)
                   for zz in (range(1 << nq) if nq <= 7 else sco + [rng.getrandbits(nq) for _ in range(300)])]
            eq2, dup2 = system_scans(sysm, ext)
            eq = [f_ for f_ in eq if f_ in eq2]
            dup = [d_ for d_ in dup if d_ in dup2]
        assert not eq and not dup, ("equivalent wire / duplicate read", p, eq[:5], dup[:5])
        if verbose:
            print("ok", p, "GQ", cf["GQ"], "GR", cf["GR"], "GA1", cf["servers"][0]["GA"], flush=True)
    return checked


# --------------------------------------------------------------------------------------------- native points
PARAMS = [(5, 20, 20)]          # kappa = 15, c1 = 32: l1 = l2 = l3 = 2^20, n0 = 2^60 >= 10^18


def native_points():
    return [point(g, b, l) for g, b, l in PARAMS]


def _pid(p):
    pp = p["params"]
    return "cube%dg%db%dl%d" % (pp["kappa"], pp["gamma"], pp["beta"], pp["lam"])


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
        print(_json.dumps({"mode": "small_case_test", "passed": True, "checked": checked,
                           "cases": [list(c) for c in SMALL_CASES]}))
    elif mode == "size":
        k = int(req["k"])
        out = []
        for p in native_points():
            s1, s2 = p["servers"]
            out.append({
                "id": _pid(p), "n0": str(p["n0"]),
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
