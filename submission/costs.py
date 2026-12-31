"""Cost script: two-server XOR PIR with affine subset tables (rules.md revision 6.4).

Standard library only, exact integers, deterministic.

The scheme (proof.md) groups the rows of a block matrix into groups of k rows and stores, for every group, the 2^k
affine combinations C xor (XOR of a subset of the group's rows), where the constant C is the first row of the next
group of the same segment. The k query bits of a group address its table directly (pure wiring), so a server reads
one block per group and XORs them. Every cost of the theorem is a closed form in (N, alpha, k); `point()` evaluates
exactly those expressions. The rest of this file builds the actual circuits for a generic block width
omega = 2^kappa (the theorem fixes kappa = 15, omega = w = 32768) and, in `small_case_test()`, checks on small
instances:

  * the gate counts of the built preprocessing / query / answer / reconstruction circuits equal the closed forms;
  * read counts, distinct blocks and distinct used stored bits equal the closed forms;
  * correctness on every index, coin string (all, or a random sample) and on the zero and every unit database;
    for fixed index and coins the output is an F2-linear function of the database (every circuit is XOR-linear in
    the data; the client's AND gates combine data with index-derived wires only), so this proves correctness for
    every database;
  * perfect privacy: for every index the multiset of queries over all coin strings is the full cube, once;
  * no single gate of any circuit is replaceable by {0, 1, a, ~a, b, ~b} (own inputs) without changing some output
    (stored structure, queries, answers, reconstruction output) on some execution; there are no NOT gates.

Theorem parameters: integers N, alpha >= 2, k >= 2 with k | 2^alpha, 2^alpha >= 3k, 2^alpha <= N,
U = ceil(N / 2^alpha), rho = N - (U - 1) 2^alpha, k | rho and rho >= 3k.  T = N / k tables.
Dec(d) = 0 for d <= 1, Dec(d) = 2^d + Dec(floor(d/2)) + Dec(ceil(d/2)).

  Both servers: S = w 2^k T, R = B = T, U = w T, G_A = w (T - U), G_P = w (2^k - 1) T, C_q = 2^alpha, C_a = w U
  G_Q = 2^(alpha+1) + Dec(floor(alpha/2)) + Dec(ceil(alpha/2))
  G_R = 3wU + 2U + Dec(15) - 3
  perfect correctness, perfect privacy.
"""
import random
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


def params_ok(N, alpha, k):
    A = 1 << alpha
    if alpha < 2 or k < 2 or A % k or A < 3 * k or A > N:
        return False
    U = -(-N // A)
    rho = N - (U - 1) * A
    return rho % k == 0 and rho >= 3 * k


def segments(N, alpha):
    A = 1 << alpha
    U = -(-N // A)
    return [min(A, N - u * A) for u in range(U)]                  # r_u = rows present in segment u


def closed_form(N, alpha, k, kappa=KAPPA):
    """Every quantity of the theorem, for block width omega = 2^kappa (the theorem uses kappa = 15)."""
    assert params_ok(N, alpha, k) and kappa >= 1
    om = 1 << kappa
    A = 1 << alpha
    U = -(-N // A)
    T = N // k
    s = {"S": om * (1 << k) * T, "R": T, "B": T, "U": om * T, "GA": om * (T - U), "GP": om * ((1 << k) - 1) * T,
         "Cq": A, "Ca": om * U}
    GQ = 2 * A + Dec(alpha // 2) + Dec(alpha - alpha // 2)
    GR = 3 * om * U + 2 * U + Dec(kappa) - 3
    return {"n0": om * N, "params": {"N": N, "alpha": alpha, "k": k}, "servers": [s, dict(s)], "GQ": GQ, "GR": GR,
            "kc": "perfect", "kp": "perfect"}


def point(N, alpha, k):
    return closed_form(N, alpha, k, KAPPA)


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




def tables(N, alpha, k):
    """List of (table index tau, segment u, group h, number of groups in the segment). Table tau holds rows
    u*A + h*k + j (j < k) and lives at blocks tau*2^k .. tau*2^k + 2^k - 1; tau = u*(A/k) + h."""
    A = 1 << alpha
    out = []
    for u, r in enumerate(segments(N, alpha)):
        G = r // k
        for h in range(G):
            out.append((u * (A // k) + h, u, h, G))
    return out


def build_preprocess(N, alpha, k, kappa):
    """Inputs: the database x (om*N wires). Outputs: the stored structure, om * 2^k * (N/k) bits, in block order.
    Entry v of table (u, h), bit b: T[0] = C (the bit b of row 0 of group (h+1) mod G of segment u, a wire);
    T[v] = T[v - 2^t] XOR (bit b of row h*k + t), t = top set bit of v: one gate per entry v >= 1."""
    c = Circuit()
    om = 1 << kappa
    A = 1 << alpha
    x = [c.input() for _ in range(om * N)]
    ds = []
    for (tau, u, h, G) in tables(N, alpha, k):
        assert len(ds) == tau * (1 << k) * om
        blocks = [None] * (1 << k)
        cb = u * A + ((h + 1) % G) * k
        blocks[0] = [lit(x[cb * om + b]) for b in range(om)]
        for v in range(1, 1 << k):
            t = v.bit_length() - 1
            rb = u * A + h * k + t
            blocks[v] = [c.XOR(blocks[v - (1 << t)][b], lit(x[rb * om + b])) for b in range(om)]
        for v in range(1 << k):
            ds += blocks[v]
    return c, x, ds


def build_query(alpha):
    """Inputs: s (alpha index wires), coins z_0..z_{A-1}. Outputs q1 = z, q2_s = z_s XOR [s_wires == s]."""
    c = Circuit()
    s_w = [c.input() for _ in range(alpha)]
    z = [c.input() for _ in range(1 << alpha)]
    e = minterms(c, s_w)
    q2 = [c.XOR(lit(z[s]), e[s]) for s in range(1 << alpha)]
    q1 = [lit(z[s]) for s in range(1 << alpha)]
    return c, s_w, z, q1, q2


def build_answer(N, alpha, k, kappa):
    """A server's answer circuit (both servers are identical). Inputs q_0..q_{A-1}. For table tau (segment u,
    group h) one read node at base tau*2^k with offset v = (q_{hk}, ..., q_{hk+k-1}) (LSB first): pure wiring.
    The answer for segment u is the bitwise XOR of the blocks read for its groups."""
    c = Circuit()
    om = 1 << kappa
    A = 1 << alpha
    q = [c.input() for _ in range(A)]
    reads, ans, cur, acc = [], [], None, None
    for (tau, u, h, G) in tables(N, alpha, k):
        offs = tuple(q[h * k + j] for j in range(k))
        reads.append((tau, offs))
        blk = [lit(c.read_bit((tau, offs, b))) for b in range(om)]
        if h == 0:
            if acc is not None:
                ans += acc
            acc = blk
        else:
            acc = [c.XOR(a, b) for a, b in zip(acc, blk)]
    ans += acc
    return c, q, ans, reads


def build_reconstruct(N, alpha, kappa):
    """Inputs: offset o (kappa wires), segment u (bits of the index above kappa + alpha), answers A1, A2.
    Output: MUX-tree over u of y_u = XOR_o (e_o AND (A1[u,o] XOR A2[u,o]))."""
    c = Circuit()
    om = 1 << kappa
    U = -(-N // (1 << alpha))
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

    def __init__(self, N, alpha, k, kappa):
        self.N, self.alpha, self.k, self.kappa = N, alpha, k, kappa
        self.om, self.A = 1 << kappa, 1 << alpha
        self.pc = build_preprocess(N, alpha, k, kappa)
        self.qc = build_query(alpha)
        self.an = build_answer(N, alpha, k, kappa)
        self.rc = build_reconstruct(N, alpha, kappa)

    def prepare(self, execs):
        E = len(execs)
        mask = (1 << E) - 1
        nb = self.om * self.N
        ib = max(1, (nb - 1).bit_length())

        def cols(values, width):
            out = [0] * width
            for e, v in enumerate(values):
                while v:
                    low = v & -v
                    out[low.bit_length() - 1] |= 1 << e
                    v ^= low
            return out
        icol = cols([ex[0] for ex in execs], ib)
        zcol = cols([ex[1] for ex in execs], self.A)
        xcol = cols([ex[2] for ex in execs], nb)
        want = 0
        for e, ex in enumerate(execs):
            if (ex[2] >> ex[0]) & 1:
                want |= 1 << e
        self.cache = (mask, icol, zcol, xcol, want)
        if hasattr(self, "base"):
            del self.base
        return self.cache

    def stage_pre(self, override=None):
        mask, icol, zcol, xcol, want = self.cache
        c, x, ds = self.pc
        val = {x[p]: xcol[p] for p in range(len(x))}
        evaluate(c, val, mask, override=override)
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
        return {1: [lval(val, l, mask) for l in q1], 2: [lval(val, l, mask) for l in q2]}

    def stage_answer(self, DS, Qj, override=None):
        om, k = self.om, self.k
        mask = self.cache[0]
        cj, qw, al, _ = self.an
        vj = {qw[s]: Qj[s] for s in range(self.A)}

        def read_fn(nd, v):
            _, tau, offs, b = nd
            res = 0
            for val in range(1 << k):
                sel = mask
                for j, w in enumerate(offs):
                    sel &= v[w] if (val >> j) & 1 else ~v[w]
                res |= sel & DS[(tau * (1 << k) + val) * om + b]
            return res & mask
        evaluate(cj, vj, mask, read_fn, override=override)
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
        return lval(vr, out, mask)

    def run(self, which=None, override=None):
        """Evaluate on the prepared executions; only the stage holding the override (and the later stages)
        is recomputed. `which` names the circuit: "P", "Q", 1, 2 (answer of server 1 / 2) or "R"."""
        if which is None or not hasattr(self, "base"):
            DS = self.stage_pre()
            Q = self.stage_query()
            ans = {j: self.stage_answer(DS, Q[j]) for j in (1, 2)}
            self.base = (DS, Q, ans)
        DS, Q, ans = self.base
        if which == "P":
            DS = self.stage_pre(override)
            ans = {j: self.stage_answer(DS, Q[j]) for j in (1, 2)}
        elif which == "Q":
            Q = self.stage_query(override)
            ans = {j: self.stage_answer(DS, Q[j]) for j in (1, 2)}
        elif which in (1, 2):
            ans = dict(ans)
            ans[which] = self.stage_answer(DS, Q[which], override)
        out = self.stage_recon(ans, override if which == "R" else None)
        return DS + Q[1] + Q[2] + ans[1] + ans[2] + [out], self.cache[4]

    def circuits(self):
        return {"P": (self.pc[0], self.pc[2]), "Q": (self.qc[0], self.qc[3] + self.qc[4]),
                1: (self.an[0], self.an[2]), 2: (self.an[0], self.an[2]), "R": (self.rc[0], [self.rc[5]])}


def odc_findings(sysm, execs):
    """Single-gate replacements {0, 1, a, ~a, b, ~b} that leave every output unchanged on every given
    execution. An empty result proves that no gate of any circuit is removable this way. (The two servers run
    the same answer circuit; it is scanned once as server 1's and once as server 2's.)"""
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


# ------------------------------------------------------------------------------------------- small-case test
SMALL_CASES = [            # (N, alpha, k, kappa)
    (8, 3, 2, 1), (14, 3, 2, 1), (22, 3, 2, 1), (14, 3, 2, 2), (8, 3, 2, 3), (16, 4, 4, 1), (28, 4, 4, 1),
    (44, 4, 4, 1), (60, 4, 2, 1),
]


def simulate_reads(N, alpha, k, kappa):
    """R, worst-case distinct blocks B and used bits U: every read node addresses a different table, so every
    query gives R distinct blocks; checked here over every query for A <= 16 (otherwise all-ones and zero)."""
    A = 1 << alpha
    om = 1 << kappa
    _, _, _, reads = build_answer(N, alpha, k, kappa)
    Bmax = 0
    qs = range(1 << A) if A <= 16 else [(1 << A) - 1, 0]
    for q in qs:
        blocks = set()
        for (tau, offs) in reads:
            # the answer circuit's inputs q_0..q_{A-1} are its first A nodes, so wire id = query position
            v = sum(((q >> w) & 1) << j for j, w in enumerate(offs))
            blocks.add(tau * (1 << k) + v)
        Bmax = max(Bmax, len(blocks))
    return {"R": len(reads), "B": Bmax, "U": om * Bmax}


def small_case_test(cases=SMALL_CASES, verbose=False):
    rng = random.Random(20261231)
    checked = 0
    for (N, alpha, k, kappa) in cases:
        assert params_ok(N, alpha, k), (N, alpha, k)
        cf = closed_form(N, alpha, k, kappa)
        sysm = System(N, alpha, k, kappa)
        om, A = 1 << kappa, 1 << alpha
        n0 = om * N
        sv = cf["servers"][0]
        # 1. gate counts and message lengths of the built circuits equal the closed forms
        cp, _, ds = sysm.pc
        assert len(ds) == sv["S"] and cp.size([l[0] for l in ds]) == sv["GP"], ("GP", N, alpha, k, kappa)
        c, s_w, z_w, q1, q2 = sysm.qc
        assert c.size([l[0] for l in q2]) == cf["GQ"] and len(q1) == len(q2) == sv["Cq"], ("GQ", N, alpha)
        cj, _, al, reads = sysm.an
        assert cj.size([l[0] for l in al]) == sv["GA"] and len(al) == sv["Ca"], ("GA", N, alpha, k)
        cr, _, _, _, _, out = sysm.rc
        assert cr.size([out[0]]) == cf["GR"], ("GR", N, alpha, kappa)
        # 2. read nodes, distinct blocks, used bits (the answer circuit's q inputs are wires 0..A-1)
        sim = simulate_reads(N, alpha, k, kappa)
        assert sim["R"] == sv["R"] and sim["B"] == sv["B"] and sim["U"] == sv["U"], ("RBU", sim, sv)
        # 3. privacy: for every index, q1 = z and q2 takes every value of {0,1}^A exactly once over the coins
        if A <= 8:
            zs = list(range(1 << A))
            execs = [(i, zz, 0) for i in range(n0) for zz in zs]
            sysm.prepare(execs)
            outs, _ = sysm.run()
            off = len(ds)
            for i in range(n0):
                seen2 = set()
                for t, zz in enumerate(zs):
                    e = i * len(zs) + t
                    assert sum(((outs[off + kk] >> e) & 1) << kk for kk in range(A)) == zz
                    seen2.add(sum(((outs[off + A + kk] >> e) & 1) << kk for kk in range(A)))
                assert len(seen2) == len(zs), ("privacy", i)
            checked += len(execs)
        # 4. correctness on the zero and every unit database (linearity gives every database), every index,
        #    the zero, all-ones and 14 random coin strings, plus 8 random databases
        dbs = [0] + [1 << p for p in range(n0)] + [rng.getrandbits(n0) for _ in range(8)]
        coins = [0, (1 << A) - 1] + [rng.getrandbits(A) for _ in range(14)]
        execs = [(i, zz, x) for x in dbs for i in range(n0) for zz in coins]
        sysm.prepare(execs)
        outs, want = sysm.run()
        assert outs[-1] == want, ("correctness", N, alpha, k, kappa)
        checked += len(execs)
        # 5. single-gate ODC scan over all circuits (testing a subset of executions can only over-report)
        sdb = [0, (1 << n0) - 1] + [rng.getrandbits(n0) for _ in range(12)]
        sco = [0, (1 << A) - 1] + [rng.getrandbits(A) for _ in range(4)]
        sub = [(i, zz, x) for x in sdb for i in range(n0) for zz in sco]
        f = odc_findings(sysm, sub)
        assert not f, ("odc", N, alpha, k, kappa, f[:5])
        if verbose:
            print("ok", (N, alpha, k, kappa), "GQ", cf["GQ"], "GR", cf["GR"], "GP", sv["GP"], "execs", len(execs))
    return checked


# --------------------------------------------------------------------------------------------- native points
PARAMS = [(10 ** 18 // W, 30, 4)]       # N = 30,517,578,125,000 blocks (n0 = 10^18), alpha = 30, k = 4


def native_points():
    return [point(N, a, k) for N, a, k in PARAMS]


def _pid(p):
    return "aff%da%dk%d" % (p["params"]["N"], p["params"]["alpha"], p["params"]["k"])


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
        kk = int(req["k"])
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
        res = {"mode": "size", "k": kk, "count": len(out), "pts": out}
        if kk == 18:
            res["candidate"] = {"conversion": {"kind": "pad", "x": out[0]["id"], "y": "", "a": "1", "b": "1"},
                                "scores": {key: str(v) for key, v in scores(native_points()[0]).items()}}
        print(_json.dumps(res))
    else:
        raise ValueError("unknown mode: %r" % (mode,))


if __name__ == "__main__":
    _yukon_entrypoint()
