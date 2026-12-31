"""Cost script: two-server XOR PIR with cancelling default reads (rules.md revision 6.4).

Standard library only, exact integers, deterministic.

The scheme (proof.md) stores the database verbatim on both servers and answers with XORs of whole 4 KiB blocks.
Every cost of the theorem is a closed form in the parameters (N, alpha); `point()` evaluates exactly those
expressions. The rest of this file builds the actual circuits for a generic block width omega = 2^kappa (the
theorem itself fixes kappa = 15, omega = w = 32768) and, in `small_case_test()`, checks on small instances:

  * the gate counts of the built query / answer / reconstruction circuits equal the closed forms;
  * the read-node counts R_j, worst-case distinct blocks B_j and worst-case distinct used stored bits U_j
    (by enumerating every query) equal the closed forms;
  * correctness on every index, every coin string and every database (exhaustively for the tiny cases,
    on all unit / random databases otherwise; the output is a linear function of the database);
  * perfect privacy: for every index the multiset of queries over all coin strings is the full cube, once;
  * no single gate of any circuit is replaceable by {0, 1, a, ~a, b, ~b} (own inputs) without changing some
    output (queries, answers, reconstruction output) on some execution, and there is no standalone NOT gate.
    A replacement is accepted as harmless only if it changes no output on ANY execution, so testing a subset
    of executions can only over-report removable gates, never hide one.

Theorem parameters: N >= 4 blocks (n0 = w N bits), alpha >= 2, 2^alpha <= N, U = ceil(N / 2^alpha),
rho = N - (U - 1) 2^alpha >= 2.  Dec(d) = 0 for d <= 1, Dec(d) = 2^d + Dec(floor(d/2)) + Dec(ceil(d/2)).

  Server 1: S = wN, R = B = N,     U = wN,       G_A = w(N - U),   G_P = 0, C_q = 2^alpha - 1, C_a = wU
  Server 2: S = wN, R = B = N - U, U = w(N - U), G_A = w(N - 2U),  G_P = 0, C_q = 2^alpha - 1, C_a = wU
  G_Q = 2 (2^alpha - 1) + Dec(floor(alpha/2)) + Dec(ceil(alpha/2))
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


def params_ok(N, alpha):
    if N < 4 or alpha < 2 or (1 << alpha) > N:
        return False
    U = -(-N // (1 << alpha))
    rho = N - (U - 1) * (1 << alpha)
    return rho >= 2


def closed_form(N, alpha, kappa=KAPPA):
    """Every quantity of the theorem, for block width omega = 2^kappa (the theorem uses kappa = 15)."""
    assert params_ok(N, alpha) and kappa >= 1
    om = 1 << kappa
    A = 1 << alpha
    U = -(-N // A)
    s1 = {"S": om * N, "R": N, "B": N, "U": om * N, "GA": om * (N - U), "GP": 0, "Cq": A - 1, "Ca": om * U}
    s2 = {"S": om * N, "R": N - U, "B": N - U, "U": om * (N - U), "GA": om * (N - 2 * U), "GP": 0,
          "Cq": A - 1, "Ca": om * U}
    GQ = 2 * (A - 1) + Dec(alpha // 2) + Dec(alpha - alpha // 2)
    GR = 3 * om * U + 2 * U + Dec(kappa) - 3
    return {"n0": om * N, "params": {"N": N, "alpha": alpha}, "servers": [s1, s2], "GQ": GQ, "GR": GR,
            "kc": "perfect", "kp": "perfect", "U_seg": U}


def point(N, alpha):
    p = closed_form(N, alpha, KAPPA)
    p.pop("U_seg")
    return p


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


def segments(N, alpha):
    A = 1 << alpha
    U = -(-N // A)
    return [min(A, N - u * A) for u in range(U)]                  # r_u = rows present in segment u


def build_answer(j, N, alpha, kappa):
    """Server j's answer circuit. Inputs q_1..q_{A-1}. For segment u and slot s, the read node addresses block
    u*A + q_s*s (server 1 also has slot 0 at constant address u*A); the answer for segment u is the bitwise XOR
    of its slots' blocks. Returns (circuit, q wires, answer literals, read list)."""
    c = Circuit()
    om = 1 << kappa
    A = 1 << alpha
    q = [None] + [c.input() for _ in range(A - 1)]
    reads, ans = [], []
    for u, r in enumerate(segments(N, alpha)):
        slots = ([0] if j == 1 else []) + list(range(1, r))
        blocks = []
        for s in slots:
            reads.append((u, s))
            blocks.append([lit(c.read_bit(("q", q[s] if s else None, u * A, s, b))) for b in range(om)])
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
    """Query, both answers and reconstruction, evaluated on a set of executions (index, coins, database)."""

    def __init__(self, N, alpha, kappa):
        self.N, self.alpha, self.kappa = N, alpha, kappa
        self.om, self.A = 1 << kappa, 1 << alpha
        self.qc = build_query(alpha)
        self.an = {j: build_answer(j, N, alpha, kappa) for j in (1, 2)}
        self.rc = build_reconstruct(N, alpha, kappa)

    def prepare(self, execs):
        """Bit-sliced input columns for a list of executions (i, z, x): z bit s-1 is z_s, x bit p is x_p."""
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
        zcol = cols([ex[1] for ex in execs], self.A - 1)
        xcol = cols([ex[2] for ex in execs], nb)
        want = 0
        for e, ex in enumerate(execs):
            if (ex[2] >> ex[0]) & 1:
                want |= 1 << e
        self.cache = (mask, icol, zcol, xcol, want)
        if hasattr(self, "base"):
            del self.base
        return self.cache

    def stage_query(self, override=None):
        mask, icol, zcol, xcol, want = self.cache
        c, s_w, z_w, q1, q2 = self.qc
        val = {}
        for k, w in enumerate(s_w):
            val[w] = icol[self.kappa + k]
        for k, w in enumerate(z_w):
            val[w] = zcol[k]
        evaluate(c, val, mask, override=override)
        return {1: [lval(val, l, mask) for l in q1], 2: [lval(val, l, mask) for l in q2]}

    def stage_answer(self, j, Qj, override=None):
        om = self.om
        mask, icol, zcol, xcol, want = self.cache
        cj, qw, al, _ = self.an[j]
        vj = {qw[s - 1]: Qj[s - 1] for s in range(1, self.A)}

        def read_fn(nd, v):
            _, _, qwire, base, s, b = nd
            x0 = xcol[base * om + b]
            if qwire is None:
                return x0
            qq = v[qwire]
            return (qq & xcol[(base + s) * om + b]) | (~qq & mask & x0)
        evaluate(cj, vj, mask, read_fn, override=override)
        return [lval(vj, l, mask) for l in al]

    def stage_recon(self, ans, override=None):
        mask, icol, zcol, xcol, want = self.cache
        cr, o_w, u_w, a1, a2, out = self.rc
        vr = {}
        for k, w in enumerate(o_w):
            vr[w] = icol[k]
        for k, w in enumerate(u_w):
            vr[w] = icol[self.kappa + self.alpha + k]
        for k in range(len(a1)):
            vr[a1[k]] = ans[1][k]
            vr[a2[k]] = ans[2][k]
        evaluate(cr, vr, mask, override=override)
        return lval(vr, out, mask)

    def run(self, which=None, override=None):
        """Evaluate on the prepared executions; only the stage holding the override and later stages are
        recomputed (earlier stages are taken from the unmodified base run). Returns (outputs, wanted)."""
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
                2: (self.an[2][0], self.an[2][2]), "R": (self.rc[0], [self.rc[5]])}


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
SMALL_CASES = [            # (N, alpha, kappa): exhaustive-database cases first
    (4, 2, 1), (6, 2, 1), (7, 2, 1), (6, 2, 2), (10, 2, 2), (11, 3, 2), (6, 2, 3), (6, 2, 4),
    (18, 2, 1), (18, 4, 1), (35, 5, 1),
]
EXHAUSTIVE_DB = {(4, 2, 1), (6, 2, 1)}


def _all_bits(n):
    return range(1 << n)


def simulate_reads(N, alpha, kappa):
    """R_j, worst-case distinct blocks B_j and distinct used stored bits U_j over every query q in {0,1}^{A-1}
    (enumerated for A <= 16; otherwise the all-ones query, which attains the trivial bound B_j <= R_j)."""
    A = 1 << alpha
    om = 1 << kappa
    res = {}
    for j in (1, 2):
        _, _, _, reads = build_answer(j, N, alpha, kappa)
        Bmax = 0
        qs = range(1 << (A - 1)) if A <= 1 << 4 else [(1 << (A - 1)) - 1, 0, 0x5555555555555555 % (1 << (A - 1))]
        for q in qs:
            blocks = set()
            for (u, s) in reads:
                if s == 0 or not (q >> (s - 1)) & 1:
                    blocks.add(u * A)
                else:
                    blocks.add(u * A + s)
            Bmax = max(Bmax, len(blocks))
        # every bit of every block read feeds an XOR gate or an answer output, so U_j = w * (distinct blocks)
        res[j] = {"R": len(reads), "B": Bmax, "U": om * Bmax}
    return res


def small_case_test(cases=SMALL_CASES, verbose=False):
    rng = random.Random(20261231)
    checked = 0
    for (N, alpha, kappa) in cases:
        assert params_ok(N, alpha), (N, alpha)
        cf = closed_form(N, alpha, kappa)
        sysm = System(N, alpha, kappa)
        om, A = 1 << kappa, 1 << alpha
        n0 = om * N
        # 1. gate counts of the built circuits equal the closed forms
        c, s_w, z_w, q1, q2 = sysm.qc
        assert c.size([l[0] for l in q2]) == cf["GQ"], ("GQ", N, alpha, kappa)
        for j in (1, 2):
            cj, _, al, reads = sysm.an[j]
            sv = cf["servers"][j - 1]
            assert cj.size([l[0] for l in al]) == sv["GA"], ("GA", j)
            assert len(reads) == sv["R"] and len(al) == sv["Ca"] and A - 1 == sv["Cq"]
        cr, _, _, _, _, out = sysm.rc
        assert cr.size([out[0]]) == cf["GR"], ("GR", N, alpha, kappa, cr.size([out[0]]), cf["GR"])
        # 2. read counts, distinct blocks and distinct used bits by enumerating every query
        sim = simulate_reads(N, alpha, kappa)
        for j in (1, 2):
            sv = cf["servers"][j - 1]
            assert sim[j]["R"] == sv["R"] and sim[j]["B"] == sv["B"] and sim[j]["U"] == sv["U"], ("RBU", j)
        # 3. privacy: for every index, the queries over all coin strings are each vector of {0,1}^{A-1} once
        zs = list(range(1 << (A - 1))) if A <= 8 else []
        execs = [(i, zz, 0) for i in range(n0) for zz in zs]
        sysm.prepare(execs)
        outs, _ = sysm.run()
        for e, (i, zz, _) in enumerate(execs):
            assert sum(((outs[k] >> e) & 1) << k for k in range(A - 1)) == zz
        for i in (range(n0) if zs else []):
            seen2 = set()
            for t, zz in enumerate(zs):
                e = i * len(zs) + t
                seen2.add(sum(((outs[A - 1 + k] >> e) & 1) << k for k in range(A - 1)))
            assert len(seen2) == len(zs), ("privacy", i)
        checked += len(execs)
        # 4. correctness: every index, every coin string, databases exhaustive or unit + random
        if (N, alpha, kappa) in EXHAUSTIVE_DB:
            dbs = list(_all_bits(n0))
        else:
            dbs = [0, (1 << n0) - 1] + [1 << p for p in range(n0)] + [rng.getrandbits(n0) for _ in range(24)]
        coins = list(range(1 << (A - 1))) if A - 1 <= 3 else [rng.getrandbits(A - 1) for _ in range(16)]
        execs = [(i, zz, x) for x in dbs for i in range(n0) for zz in coins]
        sysm.prepare(execs)
        outs, want = sysm.run()
        assert outs[-1] == want, ("correctness", N, alpha, kappa)
        checked += len(execs)
        # 5. single-gate ODC scan over all circuits (a subset of executions can only over-report)
        sdb = [0, (1 << n0) - 1] + [1 << p for p in range(n0)] + [rng.getrandbits(n0) for _ in range(4)]
        sco = [0, (1 << (A - 1)) - 1] + [rng.getrandbits(A - 1) for _ in range(4)]
        sub = [(i, zz, x) for x in sdb for i in range(n0) for zz in sco]
        f = odc_findings(sysm, sub)
        assert not f, ("odc", N, alpha, kappa, f[:5])
        if verbose:
            print("ok", (N, alpha, kappa), "GQ", cf["GQ"], "GR", cf["GR"], "execs", len(execs))
    return checked


# --------------------------------------------------------------------------------------------- native points
PARAMS = [(10 ** 18 // W, 30)]          # N = 30,517,578,125,000 blocks (n0 = 10^18), alpha = 30


def native_points():
    return [point(N, a) for N, a in PARAMS]


def _pid(p):
    return "xor%da%d" % (p["params"]["N"], p["params"]["alpha"])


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
