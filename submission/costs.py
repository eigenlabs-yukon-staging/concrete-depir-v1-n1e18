"""Two-server XOR PIR with chained covering-code tables and cancelling default reads (proof.md).

Standard library only, exact integers. Modes (JSON on stdin):
  {"mode": "size", "k": 18}             the native point in the depir_point format (with the pad candidate)
  {"mode": "small_case_test", "k": 18}  small-case tests of every procedure-defined count and circuit (proof.md §7)
  {"mode": "deep_scan", "part": 0..11}  optional: single-gate ODC scan of 1/12 of the listed lookup circuit
"""
import itertools
import random
from functools import lru_cache

W = 32768
KAPPA = 15                      # w = 2^KAPPA
ZERO, ONE = -1, -2              # constant nodes (same convention as checkers/reference_circuits.py)

# ------------------------------------------------------------------------------------------------- chains
# A chain is a list of components (m_i, columns_i, jl_i, jr_i): m_i rows, the columns of a parity-check matrix of
# a binary covering code (bit r = row r), and the indices of its left / right junction columns (None at the ends).
C12 = [1, 2, 4, 8, 16, 24, 32, 64, 128, 256, 465, 512, 597, 930, 1024, 1089, 1823, 2048, 2131, 2724, 3430, 3469,
       3715]                    # a [23, 11] code with covering radius 4 (as in the earlier covering-code submission)
GOLAY = [1, 2, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 1141, 1183, 1355, 1763, 435, 870, 1740, 493, 986, 1972, 797,
         1594]                  # x^i mod g(x), g = x^11+x^10+x^6+x^5+x^4+x^2+1: the [23, 12] binary Golay code, R = 3
CHAINS = {
    "cg2": [(12, C12, None, 0), (11, GOLAY, 0, 1), (11, GOLAY, 0, None)],       # listed: m = 34, K = 67, R = 10
    # small chains for the small-case test (found by random search among chains whose lookup circuit passes
    # lookup_check exhaustively)
    "s2a": [(3, [3, 5, 2, 1, 4, 7], None, 0), (2, [3, 1, 2], 0, None)],
    "s2b": [(4, [9, 11, 2, 13, 12], None, 0), (2, [2, 3, 1], 2, None)],
    "s3a": [(2, [2, 1, 3], None, 1), (3, [1, 4, 3, 7, 5, 6, 2], 0, 2), (2, [1, 2, 3], 0, None)],
    "s3b": [(2, [1, 2, 3], None, 0), (3, [5, 2, 3, 6, 7, 4, 1], 2, 4), (2, [2, 3, 1], 1, None)],
}


# ====================================================================================== gate-level circuits


def popc(v):
    return bin(v).count("1")


def or_tree(c, items):
    """Balanced OR tree over the literal list (adjacent pairs at each level, an odd last item passes up)."""
    while len(items) > 1:
        nxt = [c.OR(items[k], items[k + 1]) for k in range(0, len(items) - 1, 2)]
        if len(items) % 2:
            nxt.append(items[-1])
        items = nxt
    return items[0]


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




# ====================================================================================== chain codes: reference

@lru_cache(maxsize=None)
def comp_info(name, i):
    m, cols, jl, jr = CHAINS[name][i]
    rest = [k for k in range(len(cols)) if k not in (jl, jr)]
    return m, cols, jl, jr, rest

@lru_cache(maxsize=None)
def frame(name):
    """Offsets of the group frame: 0 = D copy; then per component its rest columns, then its right junction.
    Returns (K, shift_i (row shift of comp i), offs[i][k] = offset of rest column k of comp i, joff[t])."""
    off = 1; shifts = []; offs = []; joff = []; sh = 0
    ch = CHAINS[name]
    for i, (m, cols, jl, jr) in enumerate(ch):
        shifts.append(sh); sh += m
        _, _, _, _, rest = comp_info(name, i)
        offs.append({k: off + t for t, k in enumerate(rest)}); off += len(rest)
        if jr is not None:
            joff.append(off); off += 1
    return off - 1, tuple(shifts), offs, tuple(joff)

@lru_cache(maxsize=None)
def rest_table(name, i):
    """For every y in GF(2)^m_i: the fewest rest columns (indices into cols) summing to y, lexicographically least
    increasing tuple."""
    m, cols, jl, jr, rest = comp_info(name, i)
    best = {0: ()}
    frontier = [((), 0)]
    while len(best) < (1 << m):
        nxt = []
        for tup, v in frontier:
            start = rest.index(tup[-1]) + 1 if tup else 0
            for k in rest[start:]:
                nxt.append((tup + (k,), v ^ cols[k]))
        nxt.sort()
        for t2, v2 in nxt:
            if v2 not in best:
                best[v2] = t2
        frontier = nxt
        assert frontier
    return tuple(best[y] for y in range(1 << m))

def configs(name, i):
    m, cols, jl, jr, rest = comp_info(name, i)
    return [(l, r) for l in ((0, 1) if jl is not None else (0,)) for r in ((0, 1) if jr is not None else (0,))]

def y_of(name, i, x, l, r):
    m, cols, jl, jr, rest = comp_info(name, i)
    return x ^ (cols[jl] if l else 0) ^ (cols[jr] if r else 0)

def count(name, i, x, l, r):
    return len(rest_table(name, i)[y_of(name, i, x, l, r)]) + r      # owned right junction counted

@lru_cache(maxsize=None)
def classes(name, i):
    """class id of every x_i: index of its profile (count under each config) in the sorted profile list."""
    m = CHAINS[name][i][0]
    cf = configs(name, i)
    prof = [tuple(count(name, i, x, l, r) for (l, r) in cf) for x in range(1 << m)]
    plist = sorted(set(prof))
    return plist, tuple(plist.index(p) for p in prof)

def totals(name, ks, js):
    """total read count for class tuple ks and junction vector js."""
    c = len(CHAINS[name])
    tot = 0
    for i in range(c):
        l = js[i - 1] if i > 0 else 0
        r = js[i] if i < c - 1 else 0
        plist, _ = classes(name, i)
        tot += plist[ks[i]][configs(name, i).index((l, r))]
    return tot

def chain_R(name):
    c = len(CHAINS[name])
    best = 0
    for ks in itertools.product(*[range(len(classes(name, i)[0])) for i in range(c)]):
        best = max(best, min(totals(name, ks, js) for js in itertools.product((0, 1), repeat=c - 1)))
    return best


def decide(name, ks, R):
    """Junction bits for class tuple ks: the pruned decision netlist's value (decision.py)."""
    return decision_netlist(name, R)["dec"][tuple(ks)]

def check_decision(name, R):
    c = len(CHAINS[name])
    for ks in itertools.product(*[range(len(classes(name, i)[0])) for i in range(c)]):
        assert totals(name, ks, decide(name, ks, R)) <= R, (name, ks)

def entries(name, x, R):
    """Reference: the R slot offsets for group input x (int, comp i bits at shift_i)."""
    ch = CHAINS[name]; c = len(ch)
    K, sh, offs, joff = frame(name)
    xs = [(x >> sh[i]) & ((1 << ch[i][0]) - 1) for i in range(c)]
    ks = tuple(classes(name, i)[1][xs[i]] for i in range(c))
    js = decide(name, ks, R)
    ind = set()
    for i in range(c):
        l = js[i - 1] if i > 0 else 0
        r = js[i] if i < c - 1 else 0
        for k in rest_table(name, i)[y_of(name, i, xs[i], l, r)]:
            ind.add(offs[i][k])
        if r:
            ind.add(joff[i])
    left_end = joff[-1] if c >= 2 else K          # left part: offsets 1..left_end (c = 1: all)
    if c == 1:
        left_end = K
    elif c == 2:
        left_end = joff[0]
    else:
        left_end = joff[1]
    L = sorted(o for o in ind if o <= left_end)
    Rr = sorted((o for o in ind if o > left_end), reverse=True)
    assert len(L) + len(Rr) <= R
    slots = [0] * R
    for t, o in enumerate(L):
        slots[t] = o
    for t, o in enumerate(Rr):
        slots[R - 1 - t] = o
    return tuple(slots)

def form_of(name, o):
    """row-combination (bit i = group row i) and D flag of frame offset o."""
    ch = CHAINS[name]; c = len(ch)
    K, sh, offs, joff = frame(name)
    if o == 0:
        return 0, 1
    for i in range(c):
        m, cols, jl, jr, rest = comp_info(name, i)
        for k, oo in offs[i].items():
            if oo == o:
                h = cols[k] << sh[i]
                return h, 1 - popc(h) % 2
        if i < c - 1 and joff[i] == o:
            h = (cols[jr] << sh[i]) | (ch[i + 1][1][ch[i + 1][2]] << sh[i + 1])
            return h, 1 - popc(h) % 2
    raise ValueError(o)



# ====================================================================================== decision netlist

def xor_tree(c, items):
    while len(items) > 1:
        nxt = [c.XOR(items[k], items[k + 1]) for k in range(0, len(items) - 1, 2)]
        if len(items) % 2:
            nxt.append(items[-1])
        items = nxt
    return items[0]


def initial_decision(c, cls, P, R, nc):
    """The unpruned decision (proof.md): use a junction only when needed, last junction first."""
    if nc == 2:
        terms = []
        for k2, pd in enumerate(P[1]):
            need = R + 1 - pd[0]
            ks1 = [cls[0][k1] for k1, pa in enumerate(P[0]) if pa[0] >= need]
            if not ks1:
                continue
            terms.append(cls[1][k2] if len(ks1) == len(P[0]) else c.AND(cls[1][k2], xor_tree(c, ks1)))
        return [xor_tree(c, terms)]
    pair = {}

    def pw(k1, k2):
        if (k1, k2) not in pair:
            pair[(k1, k2)] = c.AND(cls[0][k1], cls[1][k2])
        return pair[(k1, k2)]
    n1, n2 = len(P[0]), len(P[1])

    def nested(valf):
        vals = {(k1, k2): valf(P[0][k1], P[1][k2]) for k1 in range(n1) for k2 in range(n2)}
        Q, acc = {}, None
        lo_, hi_ = min(vals.values()), max(vals.values())
        for v in range(hi_, lo_, -1):
            new = [pw(k1, k2) for (k1, k2), vv in sorted(vals.items()) if vv == v]
            if new:
                t = xor_tree(c, new)
                acc = t if acc is None else c.XOR(acc, t)
            Q[v] = acc
        return Q, lo_, hi_

    def cond(Q, lo, hi, needf):
        terms = []
        for k3, pd in enumerate(P[2]):
            need = needf(pd)
            if need > hi:
                continue
            terms.append(cls[2][k3] if need <= lo else c.AND(cls[2][k3], Q[need]))
        return xor_tree(c, terms) if terms else None
    Qu, lo, hi = nested(lambda a, cc: min(a[0] + cc[0], a[1] + cc[2]))
    j2 = cond(Qu, lo, hi, lambda d: R + 1 - d[0])
    Q0, lo0, hi0 = nested(lambda a, cc: a[0] + cc[0])
    Q1, lo1, hi1 = nested(lambda a, cc: a[0] + cc[1])
    c0 = cond(Q0, lo0, hi0, lambda d: R + 1 - d[0])
    c1 = cond(Q1, lo1, hi1, lambda d: R + 1 - d[1])
    m10 = c.AND((j2[0], j2[1] ^ 1), c0)
    m11 = c.AND(j2, c1)
    return [c.XOR(m10, m11), j2]


@lru_cache(maxsize=None)
def decision_netlist(name, R):
    nc = len(CHAINS[name])
    P = [classes(name, i)[0] for i in range(nc)]
    tuples = list(itertools.product(*[range(len(p)) for p in P]))
    T = len(tuples)
    full = (1 << T) - 1
    if nc == 1:
        return {"c": None, "cin": {}, "over": {}, "outs": [], "tt": {}, "tuples": tuples,
                "dec": {ks: () for ks in tuples}}
    cd = Circuit()
    cin = {(i, k): cd.input() for i in range(nc) for k in range(len(P[i]))}
    cls = [[lit(cin[(i, k)]) for k in range(len(P[i]))] for i in range(nc)]
    outs = initial_decision(cd, cls, P, R, nc)
    incol = {}
    for t, ks in enumerate(tuples):
        for i in range(nc):
            incol[cin[(i, ks[i])]] = incol.get(cin[(i, ks[i])], 0) | (1 << t)
    jvs = list(itertools.product((0, 1), repeat=nc - 1))
    allowed = {jv: sum(1 << t for t, ks in enumerate(tuples) if totals(name, ks, jv) <= R) for jv in jvs}

    def run(over):
        val = {w: incol.get(w, 0) for w in cin.values()}
        evaluate(cd, val, full, override=over)
        return val

    def valid(val):
        cols = [lval(val, o, full) for o in outs]
        bad = 0
        for jv in jvs:
            ind = full
            for b, col in zip(jv, cols):
                ind &= col if b else ~col
            bad |= ind & ~allowed[jv]
        return (bad & full) == 0
    over = {}
    assert valid(run(over)), ("initial decision invalid", name)
    changed = True
    while changed:
        changed = False
        live = _live(cd, [o[0] for o in outs])
        for g in sorted((v for v in live if cd.nodes[v][0] == "g"), reverse=True):
            if g in over:
                continue
            nd = cd.nodes[g]
            for rep in (("const", 0), ("const", 1), ("wire", (nd[2], 0)), ("wire", (nd[2], 1)),
                        ("wire", (nd[3], 0)), ("wire", (nd[3], 1))):
                o2 = dict(over)
                o2[g] = rep
                if valid(run(o2)):
                    over = o2
                    changed = True
                    break
    val = run(over)
    live = _live_over(cd, [o[0] for o in outs], over)
    tt = {v: val[v] for v in live if cd.nodes[v][0] == "g" and v not in over}
    cols = [lval(val, o, full) for o in outs]
    dec = {ks: tuple((col >> t) & 1 for col in cols) for t, ks in enumerate(tuples)}
    return {"c": cd, "cin": cin, "over": over, "outs": outs, "tt": tt, "tuples": tuples, "dec": dec}


def _live_over(c, outs, over):
    """live nodes with overrides applied (an overridden gate keeps only its replacement wire)."""
    live, st = set(), [o for o in outs if o is not None and o >= 0]
    while st:
        v = st.pop()
        if v in live:
            continue
        live.add(v)
        nd = c.nodes[v]
        if v in over:
            kind, pl = over[v]
            if kind == "wire":
                st.append(pl[0])
        elif nd[0] == "g":
            st += [nd[2], nd[3]]
    return live


def instantiate(c, net, cls):
    """Build the pruned netlist in circuit c on the class wires cls[i][k]. Returns {netlist node: value}, value a
    literal or ("const", b); gates with a constant or repeated input are folded."""
    cd = net["c"]
    if cd is None:
        return {}
    inv = {w: ik for ik, w in net["cin"].items()}
    over = net["over"]
    live = _live_over(cd, [o[0] for o in net["outs"]], over)
    m = {}

    def val_of(ref):
        w, ng = ref
        v = m[w]
        if isinstance(v, tuple) and v[0] == "const":
            return ("const", v[1] ^ ng)
        return (v[0], v[1] ^ ng)
    for v in sorted(live):
        nd = cd.nodes[v]
        if nd[0] == "in":
            i, k = inv[v]
            m[v] = cls[i][k]
            continue
        if v in over:
            kind, pl = over[v]
            m[v] = ("const", pl) if kind == "const" else val_of(pl)
            continue
        t, a, b = nd[1], val_of((nd[2], 0)), val_of((nd[3], 0))
        f = lambda x, y: (t >> (2 * x + y)) & 1
        if a[0] == "const" or b[0] == "const" or a[0] == b[0]:
            if a[0] == "const" and b[0] == "const":
                m[v] = ("const", f(a[1], b[1]))
                continue
            if a[0] == "const":
                g0, g1, base = f(a[1], 0), f(a[1], 1), b
            elif b[0] == "const":
                g0, g1, base = f(0, b[1]), f(1, b[1]), a
            else:                              # same wire: a = x ^ na, b = x ^ nb
                g0, g1, base = f(a[1], b[1]), f(1 ^ a[1], 1 ^ b[1]), (a[0], 0)
                # base literal value x: x = 0 gives (a, b) = (na, nb)
            if g0 == g1:
                m[v] = ("const", g0)
            else:
                m[v] = (base[0], base[1] ^ g0) if base[0] != "const" else ("const", g0)
            continue
        m[v] = c.gate(t, a, b)
    out = {}
    for v in live:
        out[v] = m[v]
    # outputs (literals of cd) mapped
    for o in net["outs"]:
        out[o] = val_of(o)
    return out


# ====================================================================================== lookup circuit

def parts(name):
    ch = CHAINS[name]; c = len(ch)
    K, sh, offs, joff = frame(name)
    left_end = K if c == 1 else (joff[0] if c == 2 else joff[1])
    return K, left_end

@lru_cache(maxsize=None)
def comp_patterns(name, i, k, l, r):
    """Distinct indicator offset sets of comp i over the members of its class k under configuration (l, r), each
    with one member realizing it: {frozenset(offsets): x_i}."""
    K, sh, offs, joff = frame(name)
    out = {}
    T = rest_table(name, i)
    for x, kk in enumerate(classes(name, i)[1]):
        if kk != k:
            continue
        s = frozenset([offs[i][q] for q in T[y_of(name, i, x, l, r)]] + ([joff[i]] if r else []))
        out.setdefault(s, x)
    return out


@lru_cache(maxsize=None)
def comp_pairs(name, i, k, l, r, side):
    """For comp i, class k, configuration (l, r): {offset o of the comp: set of (ones of the comp before o in the
    part's order, indicator at o)} over the members of the class, and the set of totals."""
    K, sh, offs, joff = frame(name)
    c = len(CHAINS[name])
    pats = comp_patterns(name, i, k, l, r)
    os_ = sorted(set(offs[i].values()) | ({joff[i]} if i < c - 1 else set()))
    out = {}
    for o in os_:
        if side == "L":
            out[o] = frozenset((sum(1 for t in s if t < o), int(o in s)) for s in pats)
        else:
            out[o] = frozenset((sum(1 for t in s if t > o), int(o in s)) for s in pats)
    return out, frozenset(len(s) for s in pats)


@lru_cache(maxsize=None)
def reach_sets(name, R):
    """For the left part (positions p = 0..left_end-1 = offsets 1..left_end) and the right part (positions p from
    the right = offsets K, K-1, ..): the set of reachable (number of ones before p, indicator at p) pairs.
    The components occupy disjoint ranges of positions (the left part holds components 0..c-2 in order, the right
    part component c-1; for c = 1 the left part is component 0), so the pairs at a position of component i are
    {(t + b, ind)}: t a reachable total of the earlier components of the same part, (b, ind) the pair within
    component i; exact over every class tuple with its decision."""
    ch = CHAINS[name]; c = len(ch)
    K, sh, offs, joff = frame(name)
    K_, left_end = parts(name)
    P = [classes(name, i) for i in range(c)]
    LS = [set() for _ in range(left_end)]
    RS = [set() for _ in range(K - left_end)]
    left_comps = list(range(c)) if c == 1 else list(range(c - 1))
    keys = set()
    for ks in itertools.product(*[range(len(P[i][0])) for i in range(c)]):
        js = decide(name, ks, R)
        keys.add(tuple((ks[i], (js[i - 1] if i > 0 else 0, js[i] if i < c - 1 else 0)) for i in range(c)))
    done = set()
    for key in keys:
        tots = frozenset([0])
        for n_, i in enumerate(left_comps):
            sub = (i, key[i], tots)
            prs, tt = comp_pairs(name, i, key[i][0], key[i][1][0], key[i][1][1], "L")
            if sub not in done:
                done.add(sub)
                for o, pr in prs.items():
                    LS[o - 1] |= {(t + b, ind) for t in tots for (b, ind) in pr}
            tots = frozenset(t + u for t in tots for u in tt)
        if c >= 2:
            i = c - 1
            if ("R", key[i]) not in done:
                done.add(("R", key[i]))
                prs, tt = comp_pairs(name, i, key[i][0], key[i][1][0], key[i][1][1], "R")
                for o, pr in prs.items():
                    RS[K - o] |= set(pr)
    return LS, RS

@lru_cache(maxsize=None)
def reach_cfgs(name, R):
    """reachable configurations (l, r) of comp i for each of its classes, over all class tuples."""
    ch = CHAINS[name]; c = len(ch)
    P = [classes(name, i)[0] for i in range(c)]
    out = [[set() for _ in P[i]] for i in range(c)]
    for ks in itertools.product(*[range(len(P[i])) for i in range(c)]):
        js = decide(name, ks, R)
        for i in range(c):
            l = js[i - 1] if i > 0 else 0
            r = js[i] if i < c - 1 else 0
            out[i][ks[i]].add((l, r))
    return [[frozenset(s) for s in row] for row in out]


def simplest(inset, reach):
    """A predicate on configurations equal to 'cfg in inset' on the reachable set: a single literal of l or r if
    one fits (('l', 1) = l, ('l', 0) = not l, likewise r), otherwise the smallest superset form: a configuration
    set S with S & reach = inset, preferring one configuration, then the complement of one, then XOR / XNOR."""
    for var, pos in (("l", 0), ("r", 1)):
        for val in (1, 0):
            if all((cfg[pos] == val) == (cfg in inset) for cfg in reach):
                return (var, val)
    allc = [(0, 0), (0, 1), (1, 0), (1, 1)]
    pref = [(1, 0), (1, 1), (0, 1), (0, 0)]
    cands = [frozenset([a]) for a in pref[:2]] + [frozenset(allc) - {a} for a in pref[:2]] + \
        [frozenset([(0, 1), (1, 0)]), frozenset([(0, 0), (1, 1)])] + \
        [frozenset([a]) for a in pref[2:]] + [frozenset(allc) - {a} for a in pref[2:]]
    for S in cands:
        if S & reach == inset:
            return ("set", tuple(sorted(S)))
    raise ValueError((inset, reach))


def pred_wire(c, key, l, r, cache, cfgw=None, reach=None):
    if key in cache:
        return cache[key]
    if key[0] in ("l", "r"):
        w = l if key[0] == "l" else r
        out = w if key[1] == 1 else (w[0], w[1] ^ 1)
    else:
        sub = set(key[1])
        allc = {(0, 0), (0, 1), (1, 0), (1, 1)}
        comp = allc - sub

        def get(k):
            w = cfgw[k]
            if callable(w):
                w = cfgw[k] = w()
            return w
        if len(sub) == 1:
            out = get(tuple(sub)[0])
        elif len(comp) == 1:
            w = get(tuple(comp)[0])
            out = (w[0], w[1] ^ 1)
        elif sub == {(0, 1), (1, 0)}:
            out = get("x")
        elif sub == {(0, 0), (1, 1)}:
            w = get("x")
            out = (w[0], w[1] ^ 1)
        else:
            raise ValueError(("predicate", key))
    cache[key] = out
    return out


def thresholds(c, ys, S, override=None):
    """ys: indicator literals of a part in order; S[p]: reachable (before, ind) pairs at p. Builds T[(u, j)] =
    [ones among ys[:u] >= j] for 1 <= j and u = 0..len, omitting constants (returns None for constant 0) and aliasing
    equal wires. Also A[(p, j)] = [ys[p] = 1 and >= j-1 ones before] (the AND wire) when built."""
    L = len(ys)
    T = {}
    A = {}
    def Tget(u, j):
        if j <= 0:
            return "one"
        return T.get((u, j))
    for p in range(L):
        befores = {b for (b, ind) in S[p]}
        maxb = max(befores)
        for j in range(1, maxb + 2):
            # T(p+1, j) = T(p, j) OR (y_p AND T(p, j-1))
            reach_hit = any(b == j - 1 and ind for (b, ind) in S[p])
            t_old = Tget(p, j) if j <= maxb else None
            if not reach_hit:
                if t_old is not None:
                    T[(p + 1, j)] = t_old
                continue
            # a = y_p AND [before >= j-1]
            if j == 1 or all(b >= j - 1 for (b, ind) in S[p] if ind):
                a = ys[p]
            elif all(ind for (b, ind) in S[p] if b >= j - 1):
                a = Tget(p, j - 1)
            else:
                a = c.AND(ys[p], Tget(p, j - 1))
            A[(p, j)] = a
            if override and (p + 1, j) in override:
                T[(p + 1, j)] = override[(p + 1, j)]
            elif t_old is None:
                T[(p + 1, j)] = a
            elif not any(b >= j and ind for (b, ind) in S[p]) and False:
                T[(p + 1, j)] = c.OR(t_old, a)
            else:
                T[(p + 1, j)] = c.OR(t_old, a)
    return T, A

def side_terms(T, j, L, F, A=None, S=None):
    """F(p_j) AND [j-th one exists] as a list of wires to XOR. Terms: T(L, j) if F(j-1) + #changes is odd, and T(u, j)
    at every change point u of F (pairs of equal wires cancelled, constants dropped). Then each pair of
    consecutive threshold terms T(u1, j), T(u2, j) (u2 = L for the T(L, j) term), whose XOR is [u1 <= p_j < u2], is
    replaced by the wire A(p, j) when p is the only position in [u1, u2) that can hold the j-th one and A(p, j) is
    exactly [p_j = p] there (no execution has y_p = 1 with >= j ones before p)."""
    tl = T.get((L, j))
    if tl is None:
        return []
    pts = []                                   # (u, wire), u = L for T(L, j)
    if F(j - 1):
        pts.append((L, tl))
    for u in range(j, L):
        if F(u) != F(u - 1):
            pts.append((L, tl))
            tu = T.get((u, j))
            if tu is not None:
                pts.append((u, tu))
    cnt = {}
    for u, t in pts:
        cnt[t] = cnt.get(t, 0) ^ 1
    keep = []
    seen = set()
    for u, t in sorted(pts):
        if cnt.get(t) and t not in seen:
            # the position of a wire: the smallest u at which T(u, j) is this wire
            keep.append((min(uu for uu, tt in pts if tt == t), t))
            seen.add(t)
    keep.sort()
    out = []
    k = 0
    while k < len(keep):
        if A is not None and k + 1 < len(keep):
            u1, u2 = keep[k][0], keep[k + 1][0]
            cand = [q for q in range(u1, u2) if (j - 1, 1) in S[q]]
            if len(cand) == 1 and (cand[0], j) in A and not any(b >= j and ind for (b, ind) in S[cand[0]]):
                # also no position in [u1, u2) other than cand can hold the j-th one: then
                # T(u1) XOR T(u2) = [u1 <= p_j < u2] = [p_j = cand] = A(cand, j)
                out.append(A[(cand[0], j)])
                k += 2
                continue
        out.append(keep[k][1])
        k += 1
    return out



class Decoder:
    """Minterm decoder with its sub-decoders (the same gates as minterms(): split h = floor(d/2) low bits; minterm
    v = AND(high minterm v >> h, low minterm v mod 2^h)), kept for decoder-aware unions."""

    def __init__(self, c, bits):
        self.d = len(bits)
        if self.d == 1:
            b0 = bits[0]
            self.m = [(b0[0], b0[1] ^ 1), b0]
            self.lo = self.hi = None
        else:
            self.h = self.d // 2
            self.lo, self.hi = Decoder(c, bits[:self.h]), Decoder(c, bits[self.h:])
            hm = (1 << self.h) - 1
            self.m = [c.AND(self.hi.m[v >> self.h], self.lo.m[v & hm]) for v in range(1 << self.d)]

    def terms(self, S):
        """Existing wires whose disjoint union is the set S of values: a full set of high values times every low
        value is covered by the high sub-decoder's terms (recursively), a full set of low values times every high
        value by the low sub-decoder's terms, the rest by single minterms. Returns a sorted list of literals."""
        S = set(S)
        if self.d == 1:
            if len(S) == 2:
                raise ValueError("full set")
            return [self.m[v] for v in sorted(S)]
        hm = (1 << self.h) - 1
        nlo, nhi = 1 << self.h, 1 << (self.d - self.h)
        rows = {}
        for v in S:
            rows.setdefault(v >> self.h, set()).add(v & hm)
        full_hi = sorted(w for w, ls in rows.items() if len(ls) == nlo)
        out = []
        if full_hi:
            if len(full_hi) == nhi:
                raise ValueError("full set")
            out += self.hi.terms(full_hi)
        rest = {v for v in S if (v >> self.h) not in set(full_hi)}
        cols = {}
        for v in rest:
            cols.setdefault(v & hm, set()).add(v >> self.h)
        # a low value present with every high value (only possible if no high row was full)
        full_lo = sorted(u for u, hs in cols.items() if len(hs) == nhi)
        if full_lo:
            out += self.lo.terms(full_lo)
            rest = {v for v in rest if (v & hm) not in set(full_lo)}
        out += [self.m[v] for v in sorted(rest)]
        return out


XORMODE = {"cls": True, "dec": True, "ind": True}


def build_lookup(c, xs, name, R):
    """xs: group input literals (m). Returns (idx[s][b] literals or None, info)."""
    ch = CHAINS[name]; nc = len(ch)
    K, sh, offs, joff = frame(name)
    _, left_end = parts(name)
    nb = K.bit_length()
    xi = [xs[sh[i]: sh[i] + ch[i][0]] for i in range(nc)]
    P = [classes(name, i) for i in range(nc)]
    decs = [Decoder(c, xi[i]) for i in range(nc)]
    xmt = [d.m for d in decs]
    cls = []
    for i in range(nc):
        mem = {}
        for x, k in enumerate(P[i][1]):
            mem.setdefault(k, []).append(x)
        ct = xor_tree if XORMODE["cls"] else or_tree
        cls.append([ct(c, decs[i].terms(mem[k])) for k in range(len(P[i][0]))])
    # decision: the pruned decision netlist (decision_netlist) on the class wires
    net = decision_netlist(name, R)
    wmap = instantiate(c, net, cls)
    js = [wmap[o] for o in net["outs"]]
    tt = net["tt"]                        # class-level truth table of every netlist wire
    cfgw = {}
    if nc == 3:
        j1, j2 = js
        def find_or_build(f, build):
            """an existing netlist wire (or its negation) equal to f(j1, j2) on every class tuple, else build()"""
            want = 0
            for t, ks in enumerate(net["tuples"]):
                jv = net["dec"][ks]
                if f(jv[0], jv[1]):
                    want |= 1 << t
            full = (1 << len(net["tuples"])) - 1
            for ref, col in sorted(tt.items()):
                if ref in wmap and wmap[ref] is not None and not isinstance(wmap[ref], int):
                    if col == want:
                        return wmap[ref]
                    if col == (~want & full):
                        w = wmap[ref]
                        return (w[0], w[1] ^ 1)
            return build()
        nj1, nj2 = (j1[0], j1[1] ^ 1), (j2[0], j2[1] ^ 1)
        cfgw = {(1, 0): lambda: find_or_build(lambda a, b: a and not b, lambda: c.AND(j1, nj2)),
                (1, 1): lambda: find_or_build(lambda a, b: a and b, lambda: c.AND(j1, j2)),
                (0, 1): lambda: find_or_build(lambda a, b: (not a) and b, lambda: c.AND(nj1, j2)),
                (0, 0): lambda: find_or_build(lambda a, b: (not a) and not b, lambda: c.AND(nj1, nj2)),
                "x": lambda: find_or_build(lambda a, b: a != b, lambda: c.XOR(j1, j2))}
    dec_extra = {"net": net, "wmap": wmap, "boundary": len(c.nodes)}
    # indicators from x-minterms, gated by the junction bits only where the column choice depends on them
    rc = reach_cfgs(name, R)
    ind = {}
    for i in range(nc):
        m, cols, jl, jr, rest = comp_info(name, i)
        l = js[i - 1] if i > 0 else None
        r = js[i] if i < nc - 1 else None
        cf = configs(name, i)
        T = rest_table(name, i)
        lits = {}
        def cond_wire(sub):
            """wire for the configuration predicate 'config in sub' (sub: frozenset of (l, r)), simplest form."""
            key = tuple(sorted(sub))
            if key in lits:
                return lits[key]
            w = None
            allc = cf
            if l is not None and r is None:
                w = l if key == ((0, 1),) or key == ((1, 0),) else None
                w = l if sub == {(1, 0)} else (l[0], l[1] ^ 1) if sub == {(0, 0)} else w
            elif r is not None and l is None:
                w = r if sub == {(0, 1)} else (r[0], r[1] ^ 1) if sub == {(0, 0)} else None
            lits[key] = w
            return w
        for k in rest:
            groups = {}
            for x in range(1 << m):
                kc = classes(name, i)[1][x]
                reach = rc[i][kc]
                inset = frozenset(cfg for cfg in reach if k in T[y_of(name, i, x, cfg[0], cfg[1])])
                if not inset:
                    continue
                if inset == reach:
                    groups.setdefault(None, []).append(x)
                else:
                    groups.setdefault(simplest(inset, reach), []).append(x)
            terms = []
            it = xor_tree if XORMODE["ind"] else or_tree
            for key in sorted(groups, key=lambda t: (t is not None, str(t))):
                tr = it(c, decs[i].terms(groups[key]))
                terms.append(tr if key is None else c.AND(pred_wire(c, key, l, r, lits, cfgw if i == 1 else {}), tr))
            ind[offs[i][k]] = it(c, terms)
        if r is not None:
            ind[joff[i]] = r
    LS, RS = reach_sets(name, R)
    ysL = [ind[o] for o in range(1, left_end + 1)]
    ysR = [ind[o] for o in range(K, left_end, -1)]
    # empty-prefix identities (proof.md): the left part up to the end of component 0 (with its junction) is empty iff
    # x_0 = 0 and j_1 = 0; the right part (component c-1) is empty iff y = 0. When the class of 0 is {0} and the
    # empty case can only arise from x = 0 with the junction bits at 0, the threshold [non-empty] is the negated
    # class wire of 0 (no gate).
    rc = reach_cfgs(name, R)
    def empty_class(i, side):
        k0 = P[i][1][0]
        if sum(1 for k in P[i][1] if k == k0) != 1:
            return None
        if side == "L" and any(cfg[1] for cfg in rc[i][k0]):
            return None
        if side == "R":
            if any(cfg[0] for cfg in rc[i][k0]):
                return None
            m_, cols_, jl_, jr_, rest_ = comp_info(name, i)
            if jl_ is not None and any(cfg[0] for cfg in rc[i][P[i][1][cols_[jl_]]]):
                return None
        w = cls[i][k0]
        return (w[0], w[1] ^ 1)
    u0 = len(comp_info(name, 0)[4]) + (1 if nc >= 2 else 0)        # positions of component 0 in the left part
    ovL, ovR = {}, {}
    if not (nc == 3 and u0 == left_end):
        w = empty_class(0, "L")
        if w is not None and u0 <= left_end:
            ovL[(u0, 1)] = w
    if nc >= 2:
        w = empty_class(nc - 1, "R")
        if w is not None:
            ovR[(K - left_end, 1)] = w
    TL, AL = thresholds(c, ysL, LS, ovL)
    TR, AR = thresholds(c, ysR, RS, ovR)

    idx = []
    for s in range(1, R + 1):
        row = []
        jr_ = R + 1 - s
        for b in range(nb):
            terms = side_terms(TL, s, left_end, lambda p, b=b: ((p + 1) >> b) & 1, AL, LS)
            terms += side_terms(TR, jr_, K - left_end, lambda p, b=b: ((K - p) >> b) & 1, AR, RS)
            acc = None
            for t in terms:
                acc = t if acc is None else c.XOR(acc, t)
            row.append(acc)
        idx.append(row)
    return idx, {"js": js, "cls": cls, "ind": ind, "TL": TL, "TR": TR, "AL": AL, "AR": AR,
                 "boundary": dec_extra.get("boundary")}


# ======================================================================================== scheme and cost forms
@lru_cache(maxsize=None)
def Dec(d):
    """Gates of the full minterm decoder on d variables (literals are free, negations absorbed)."""
    if d <= 1:
        return 0
    return (1 << d) + Dec(d // 2) + Dec(d - d // 2)


@lru_cache(maxsize=None)
def chain_params(name):
    """(m, R, K): group rows, reads per group (= chain_R), columns of the group frame."""
    m = sum(cc[0] for cc in CHAINS[name])
    return m, chain_R(name), frame(name)[0]


def idx_bits(name):
    return frame(name)[0].bit_length()                 # offsets 0..K


@lru_cache(maxsize=None)
def chain_ok(name):
    """Structural conditions of the theorem's chains (proof.md section 1): 2 or 3 components; each with m_i >= 2
    rows and distinct nonzero columns; junction indices as stated; the rest columns of every component span its
    space (rest_table exists); the decision is valid for every class tuple and uses both values of every
    junction bit."""
    ch = CHAINS[name]
    if len(ch) not in (2, 3):
        return False
    for i, (m, cols, jl, jr) in enumerate(ch):
        if m < 2 or len(set(cols)) != len(cols) or not all(0 < h < (1 << m) for h in cols):
            return False
        if (jl is None) != (i == 0) or (jr is None) != (i == len(ch) - 1) or (jl is not None and jl == jr):
            return False
    try:
        for i in range(len(ch)):
            rest_table(name, i)
    except AssertionError:
        return False
    m, R, K = chain_params(name)
    check_decision(name, R)
    for t in range(len(ch) - 1):
        if {decide(name, ks, R)[t] for ks in decision_netlist(name, R)["tuples"]} != {0, 1}:
            return False
    return True


@lru_cache(maxsize=None)
def Lam(name):
    """Gates of one group's lookup circuit (procedure-defined count): build_lookup() on fresh inputs, live gates."""
    m, R, K = chain_params(name)
    c = Circuit()
    xs = [lit(c.input()) for _ in range(m)]
    idx, info = build_lookup(c, xs, name, R)
    return c.size([l[0] for row in idx for l in row if l is not None])


def group_columns(c, rows, D, name):
    """The K column blocks of one group, offsets 1..K of the frame (lists of literals, bitwise): column o is the XOR,
    in increasing row order, of the rows of its row vector h_o (form_of), then XOR D if |h_o| is even. Identical
    gates are built once."""
    m, R, K = chain_params(name)
    out = []
    for o in range(1, K + 1):
        h, dflag = form_of(name, o)
        sel = [rows[i] for i in range(m) if (h >> i) & 1]
        if dflag:
            sel.append(D)
        acc = sel[0]
        for rr in sel[1:]:
            acc = [c.XOR(x, y) for x, y in zip(acc, rr)]
        out.append(acc)
    return out


@lru_cache(maxsize=None)
def col_gates(name):
    """Preprocessing XOR gates per bit of one group (procedure-defined count): group_columns() on fresh one-bit
    inputs (m rows and D), live gates counted. Different groups share no gate."""
    m, R, K = chain_params(name)
    c = Circuit()
    rows = [[lit(c.input())] for _ in range(m)]
    D = [lit(c.input())]
    cols = group_columns(c, rows, D, name)
    return c.size([col[0][0] for col in cols if col[0][0] not in [r[0][0] for r in rows]])


def params_ok(N, alpha, name):
    m = chain_params(name)[0] if name in CHAINS else 0
    return name in CHAINS and chain_ok(name) and alpha >= 1 and (1 << alpha) - 1 >= m and (1 << alpha) <= N and \
        N % (1 << alpha) != 1


def segments(N, alpha):
    A = 1 << alpha
    U = -(-N // A)
    return [min(A, N - u * A) for u in range(U)]


def layout(N, alpha, name):
    """Per segment (u, r_u, G_u, e_u, base_u, length_u) in blocks. Segment storage: offset 0 = row 0 (D); group g
    at offsets 1 + g (K + 1) .. (g + 1)(K + 1): [D copy, column 1, .., column K]; then the single rows
    G_u m + 1 .. G_u m + e_u at offsets 1 + G_u (K + 1) + i. Length = 1 + G_u (K + 1) + e_u."""
    m, R, K = chain_params(name)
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
    m, R, K = chain_params(name)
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
    # B_j <= min(R_j, Sblk) and U_j <= min(w R_j, S_j): proven upper bounds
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

# ================================================================================================ circuits
def build_preprocess(N, alpha, name, kappa):
    """Inputs: the database x (om*N wires). Outputs: the stored structure in block order (layout()): row 0 and the
    single rows are copied, each group is [D copy, column 1..column K] (group_columns: the XOR of the rows of the column's row
    vector, then XOR D if its weight is even; a weight-1 column is the row's own wires)."""
    c = Circuit()
    om = 1 << kappa
    A = 1 << alpha
    m, R, K = chain_params(name)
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
    m, R, K = chain_params(name)
    q = [None] + [c.input() for _ in range(A - 1)]
    reads, ans = [], []
    logic = {}
    for (u, r, G, e, base, L) in layout(N, alpha, name):
        offs = []
        if j == 1:
            offs.append((base, ()))
        for g in range(G):
            if g not in logic:
                logic[g] = build_lookup(c, [lit(q[g * m + 1 + i]) for i in range(m)], name, R)[0]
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




# ======================================================================================== lookup and column checks
DSYM, DSYM2 = 1 << 400, 1 << 399          # D of the group's segment, D of the next segment


def col_form(name, o, shift, dsym):
    """Linear form of frame block o of a group whose rows are the symbols shift .. shift + m - 1: o = 0 is the D copy,
    o >= 1 is column o (its rows, plus D if its weight is even)."""
    if o == 0:
        return dsym
    h, dflag = form_of(name, o)
    return (h << shift) | (dsym if dflag else 0)


def follow_forms(name, model, e=0):
    """Linear forms of the blocks after a group, at offsets K + 1, K + 2, .. (up to 2^nb - 1):
      "next": the group is followed by group g + 1 of the same segment ([D copy, column 1, ..]);
      "last": the group is the last of a full segment: e single rows, then the next segment (its D, then its group 0)."""
    m, R, K = chain_params(name)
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


def _bitcols(xs, width):
    E = len(xs)
    nbytes = (E + 7) // 8
    bufs = [bytearray(nbytes) for _ in range(width)]
    for e, v in enumerate(xs):
        byte, bit = e >> 3, 1 << (e & 7)
        while v:
            low = v & -v
            bufs[low.bit_length() - 1][byte] |= bit
            v ^= low
    return [int.from_bytes(bytes(b), "little") for b in bufs]


def _lookup_eval(name, xs):
    """Build one group's lookup circuit and evaluate it on the group inputs xs. Returns (circuit, inputs, outs,
    values, mask)."""
    m, R, K = chain_params(name)
    c = Circuit()
    xin = [c.input() for _ in range(m)]
    idx, info = build_lookup(c, [lit(w) for w in xin], name, R)
    outs = [(s, b, l) for s in range(R) for b, l in enumerate(idx[s]) if l is not None]
    assert c.size([l[0] for (_, _, l) in outs]) == Lam(name), ("Lam", name)
    E = len(xs)
    mask = (1 << E) - 1
    val = dict(zip(xin, _bitcols(xs, m)))
    evaluate(c, val, mask)
    return c, xin, outs, val, mask


def _offsets(name, outcols, e):
    m, R, K = chain_params(name)
    nb = idx_bits(name)
    return [sum(1 << b for b in range(nb) if (s, b) in outcols and (outcols[(s, b)] >> e) & 1) for s in range(R)]


def lookup_odc(name, c, outs, val, mask, model="next", e=0, gate_filter=None):
    """Single-gate ODC of a lookup circuit on the evaluated inputs: for every live gate and every replacement
    {0, 1, a, ~a, b, ~b}, some input must change the XOR of the linear forms of the R blocks read (offsets beyond K
    address the following blocks, follow_forms(model, e)). Returns the list of (gate, replacement) with no such
    input on these inputs (a subset of inputs can only over-report)."""
    m, R, K = chain_params(name)
    fol = follow_forms(name, model, e)

    def form(offs):
        f = 0
        for o in offs:
            f ^= col_form(name, o, 0, DSYM) if o <= K else fol[o - K - 1]
        return f
    base_out = {(s, b): lval(val, l, mask) for (s, b, l) in outs}
    live = _live(c, [l[0] for (_, _, l) in outs])
    fan = {}
    for v in live:
        nd = c.nodes[v]
        if nd[0] == "g":
            for u in (nd[2], nd[3]):
                fan.setdefault(u, []).append(v)
    outs_of = {}
    for (s, b, l) in outs:
        outs_of.setdefault(l[0], []).append((s, b, l[1]))
    found = []
    for g in sorted(v for v in live if c.nodes[v][0] == "g"):
        if gate_filter is not None and not gate_filter(g):
            continue
        nd = c.nodes[g]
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
            kind, pl = rep
            newv = {g: (mask if pl else 0) if kind == "const" else lval(val, pl, mask)}
            for v in cone:
                n2 = c.nodes[v]
                newv[v] = eval_g(n2[1], newv.get(n2[2], val[n2[2]]), newv.get(n2[3], val[n2[3]]), mask)
            newout = dict(base_out)
            delta = 0
            for v, nv in newv.items():
                for (s, b, neg) in outs_of.get(v, []):
                    col = (~nv & mask) if neg else nv
                    newout[(s, b)] = col
                    delta |= col ^ base_out[(s, b)]
            ok = False
            while delta:
                low = delta & -delta
                x = low.bit_length() - 1
                delta ^= low
                if form(_offsets(name, newout, x)) != form(_offsets(name, base_out, x)):
                    ok = True
                    break
            if not ok:
                found.append((g, rep))
    return found


def lookup_check(name, model="next", e=0):
    """Exhaustive check of a (small) chain's lookup circuit over all 2^m group inputs x:
      (1) its live gate count is Lam(name);
      (2) the R decoded offsets equal entries(x) (the specified function T(x)), lie in [0, K], and the XOR of their
          linear forms is x plus (R + |x| mod 2) D;
      (3) no live gate equals a constant or another existing non-descendant wire, or its negation;
      (4) single-gate ODC (lookup_odc) finds nothing;
      (5) T(0) is all zeros and every frame offset 0..K is read for some x.
    Returns the number of inputs checked."""
    m, R, K = chain_params(name)
    xs = list(range(1 << m))
    c, xin, outs, val, mask = _lookup_eval(name, xs)
    base_out = {(s, b): lval(val, l, mask) for (s, b, l) in outs}
    for x in xs:
        offs = _offsets(name, base_out, x)
        assert tuple(offs) == entries(name, x, R), ("lookup circuit != T(x)", name, x)
        assert all(0 <= o <= K for o in offs), ("offset range", name, x)
        f = 0
        for o in offs:
            f ^= col_form(name, o, 0, DSYM)
        assert f == x | (DSYM if (R + popc(x)) % 2 else 0), ("decode", name, x)
    assert entries(name, 0, R) == (0,) * R, ("T(0) not empty", name)
    assert set(o for x in xs for o in entries(name, x, R)) == set(range(K + 1)), ("some block never read", name)
    live = _live(c, [l[0] for (_, _, l) in outs])
    eq = equiv_findings({"T": (c, live | set(xin), val)}, mask)
    assert not eq, ("lookup: gate equivalent to another wire", name, eq[:5])
    f = lookup_odc(name, c, outs, val, mask, model, e)
    assert not f, ("lookup ODC: removable gate", name, f[:5])
    return len(xs)


def col_check(name):
    """Functional test of the procedure-defined column circuit (group_columns, counted by col_gates): built on fresh
    one-bit inputs (the m rows and D). Every live gate is an XOR, so the circuit is GF(2)-linear and is determined by
    its values on the zero input and the m + 1 unit inputs; it is evaluated on those and on 256 random inputs (all
    2^(m+1) inputs when m <= 9), and every column output must equal its specified function
    XOR_{i in h_o} row_i XOR [|h_o| even] D. Returns the number of inputs checked."""
    m, R, K = chain_params(name)
    c = Circuit()
    rin = [c.input() for _ in range(m)]
    din = c.input()
    outs = group_columns(c, [[lit(w)] for w in rin], [lit(din)], name)
    live = _live(c, [o[0][0] for o in outs])
    assert all(c.nodes[v][1] == 0b0110 for v in live if c.nodes[v][0] == "g"), ("column circuit not XOR-only", name)
    rng = random.Random(3)
    if m <= 9:
        vs = list(range(1 << (m + 1)))
    else:
        vs = [0] + [1 << i for i in range(m + 1)] + [rng.getrandbits(m + 1) for _ in range(256)]
    E = len(vs)
    mask = (1 << E) - 1
    val = dict(zip(rin + [din], _bitcols(vs, m + 1)))
    evaluate(c, val, mask)
    got = [lval(val, o[0], mask) for o in outs]
    for e_, v in enumerate(vs):
        rows, d = v & ((1 << m) - 1), (v >> m) & 1
        for o in range(1, K + 1):
            h, dflag = form_of(name, o)
            want = (popc(rows & h) + (d if dflag else 0)) & 1
            assert ((got[o - 1] >> e_) & 1) == want, ("column circuit", name, o, v)
    return E


def lookup_samples(name, seed=5):
    """Group inputs for the listed chain's lookup tests (m too large for exhaustion):
      - one random member of every class of every component, for every class tuple;
      - every value of every component under every configuration reachable for its class (the other components'
        classes chosen so that the decision gives that configuration, random members);
      - for each part (left / right) and each position p, and every reachable pair (number of ones before p,
        indicator at p): an input realizing it (witnesses for every threshold transition);
      - 500 uniformly random inputs."""
    rng = random.Random(seed)
    ch = CHAINS[name]
    nc = len(ch)
    m, R, K = chain_params(name)
    K_, sh, offs, joff = frame(name)
    _, left_end = parts(name)
    mem = []
    for i in range(nc):
        d = {}
        for x, k in enumerate(classes(name, i)[1]):
            d.setdefault(k, []).append(x)
        mem.append(d)
    tuples = decision_netlist(name, R)["tuples"]
    xs = []
    by_cfg = [{} for _ in range(nc)]
    for ks in tuples:
        xs.append(sum(rng.choice(mem[i][ks[i]]) << sh[i] for i in range(nc)))
        js = decide(name, ks, R)
        for i in range(nc):
            cfg = (js[i - 1] if i > 0 else 0, js[i] if i < nc - 1 else 0)
            by_cfg[i].setdefault((ks[i], cfg), []).append(ks)
    rc = reach_cfgs(name, R)
    for i in range(nc):
        for v in range(1 << ch[i][0]):
            k = classes(name, i)[1][v]
            for cfg in sorted(rc[i][k]):
                ks = rng.choice(by_cfg[i][(k, cfg)])
                xs.append(sum((v if t == i else rng.choice(mem[t][ks[t]])) << sh[t] for t in range(nc)))
    # witnesses: per distinct (class, configuration) combination
    left_comps = list(range(nc - 1))
    wit = {}
    keys = {}
    for ks in tuples:
        js = decide(name, ks, R)
        key = tuple((ks[i], (js[i - 1] if i > 0 else 0, js[i] if i < nc - 1 else 0)) for i in range(nc))
        keys.setdefault(key, ks)
    done = set()
    for key, ks in sorted(keys.items()):
        base = {i: rng.choice(mem[i][ks[i]]) for i in range(nc)}
        # left part: totals of earlier components with a member each
        tots = {0: {}}
        for i in left_comps:
            pats = comp_patterns(name, i, key[i][0], key[i][1][0], key[i][1][1])
            sub = ("L", i, key[i], tuple(sorted(tots)))
            fresh = sub not in done
            done.add(sub)
            for o in (sorted(set(offs[i].values()) | {joff[i]}) if fresh else []):
                for s, x in pats.items():
                    pr = (sum(1 for t in s if t < o), int(o in s))
                    for t0, memb in tots.items():
                        kk = ("L", o, t0 + pr[0], pr[1])
                        if kk not in wit:
                            mm = dict(base)
                            mm.update(memb)
                            mm[i] = x
                            wit[kk] = sum(mm[t] << sh[t] for t in range(nc))
            nt = {}
            for t0, memb in tots.items():
                for s, x in pats.items():
                    if t0 + len(s) not in nt:
                        d2 = dict(memb)
                        d2[i] = x
                        nt[t0 + len(s)] = d2
            tots = nt
        i = nc - 1
        if ("R", key[i]) in done:
            continue
        done.add(("R", key[i]))
        pats = comp_patterns(name, i, key[i][0], key[i][1][0], key[i][1][1])
        for o in offs[i].values():
            for s, x in pats.items():
                kk = ("R", o, sum(1 for t in s if t > o), int(o in s))
                if kk not in wit:
                    mm = dict(base)
                    mm[i] = x
                    wit[kk] = sum(mm[t] << sh[t] for t in range(nc))
    xs += [wit[k] for k in sorted(wit)]
    xs += [rng.getrandbits(m) for _ in range(500)]
    return xs


def decision_check(name):
    """Exact checks of the decision netlist over every class tuple: (1) valid: the junction bits give at most R reads;
    (2) irredundant: every single-gate replacement {0, 1, a, ~a, b, ~b} of a live netlist gate makes the decision
    invalid for some class tuple; (3) no live netlist gate equals a constant, a class input or another netlist wire
    (or its negation) as a function of the class tuple. Returns the number of (gate, replacement) pairs."""
    m, R, K = chain_params(name)
    net = decision_netlist(name, R)
    check_decision(name, R)
    cd, over, outs, tuples = net["c"], net["over"], net["outs"], net["tuples"]
    full = (1 << len(tuples)) - 1
    incol = {}
    for t, ks in enumerate(tuples):
        for i in range(len(ks)):
            w = net["cin"][(i, ks[i])]
            incol[w] = incol.get(w, 0) | (1 << t)
    jvs = list(itertools.product((0, 1), repeat=len(outs)))
    allowed = {jv: sum(1 << t for t, ks in enumerate(tuples) if totals(name, ks, jv) <= R) for jv in jvs}

    def run(ov):
        val = {w: incol.get(w, 0) for w in net["cin"].values()}
        evaluate(cd, val, full, override=ov)
        return val

    def valid(val):
        cols = [lval(val, o, full) for o in outs]
        bad = 0
        for jv in jvs:
            ind = full
            for b, col in zip(jv, cols):
                ind &= col if b else ~col
            bad |= ind & ~allowed[jv]
        return (bad & full) == 0
    assert valid(run(over))
    live = _live_over(cd, [o[0] for o in outs], over)
    n = 0
    base = run(over)
    for g in sorted(v for v in live if cd.nodes[v][0] == "g" and v not in over):
        nd = cd.nodes[g]
        for rep in (("const", 0), ("const", 1), ("wire", (nd[2], 0)), ("wire", (nd[2], 1)),
                    ("wire", (nd[3], 0)), ("wire", (nd[3], 1))):
            o2 = dict(over)
            o2[g] = rep
            assert not valid(run(o2)), ("decision gate removable", name, g, rep)
            n += 1
    # equivalences among live netlist wires (gates after overrides) and class inputs, as class-tuple functions
    seen = {}
    for w in sorted(net["cin"].values()):
        seen.setdefault(base[w], w)
    for g in sorted(v for v in live if cd.nodes[v][0] == "g" and v not in over):
        v = base[g]
        assert v not in (0, full), ("decision gate constant", name, g)
        assert v not in seen and (~v & full) not in seen, ("decision gate equivalent", name, g)
        seen[v] = g
    return n


def listed_check(name):
    """Checks of the listed chain's lookup circuit (m too large for exhaustion): decision_check (exact); the circuit
    built by build_lookup has Lam(name) gates; on lookup_samples(): the decoded offsets equal entries(x) and the XOR
    of their linear forms is x plus (R + |x| mod 2) D, and no live gate equals a constant or another existing
    non-descendant wire or its negation (a subset of inputs can only over-report); T(0) is all zeros and every frame
    offset 0..K is read for some sampled x. Returns the number of inputs."""
    m, R, K = chain_params(name)
    nd_ = decision_check(name)
    xs = lookup_samples(name)
    c, xin, outs, val, mask = _lookup_eval(name, xs)
    base_out = {(s, b): lval(val, l, mask) for (s, b, l) in outs}
    for e_, x in enumerate(xs):
        offs = _offsets(name, base_out, e_)
        assert tuple(offs) == entries(name, x, R), ("lookup circuit != T(x)", name, x)
        f = 0
        for o in offs:
            f ^= col_form(name, o, 0, DSYM)
        assert f == x | (DSYM if (R + popc(x)) % 2 else 0), ("decode", name, x)
    assert entries(name, 0, R) == (0,) * R, ("T(0) not empty", name)
    assert set(o for x in xs for o in entries(name, x, R)) == set(range(K + 1)), ("some block never read", name)
    live = _live(c, [l[0] for (_, _, l) in outs])
    eq = equiv_findings({"T": (c, live | set(xin), val)}, mask)
    assert not eq, ("lookup: gate equivalent to another wire", name, eq[:5])
    return {"inputs": len(xs), "decision_replacements": nd_}


def deep_scan(name, part, parts_n=12, model="next", e=0):
    """Single-gate ODC of the listed chain's lookup circuit on lookup_samples() (not part of the timed test: about
    an hour in total): the live gates are split into parts_n parts by index; part `part` is scanned. Returns the
    findings (an empty list proves that no gate of that part is removable by a replacement)."""
    m, R, K = chain_params(name)
    xs = lookup_samples(name)
    c, xin, outs, val, mask = _lookup_eval(name, xs)
    live = sorted(v for v in _live(c, [l[0] for (_, _, l) in outs]) if c.nodes[v][0] == "g")
    chunk = set(live[part::parts_n])
    return lookup_odc(name, c, outs, val, mask, model, e, gate_filter=lambda g: g in chunk)

# ================================================================================================ test cases
SMALL_CASES = [            # (N, alpha, chain, kappa)
    (8, 3, "s2a", 1), (13, 3, "s2a", 1), (8, 3, "s2b", 1), (8, 3, "s2b", 2),
    (8, 3, "s3a", 1), (12, 3, "s3a", 1), (16, 4, "s3a", 1), (8, 3, "s3b", 1),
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
        m = chain_params(name)[0]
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
PARAMS = [(10 ** 18 // W, 30, "cg2")]   # N = 30,517,578,125,000 blocks (n0 = 10^18), alpha = 30, m = 34, R = 10


def native_points():
    return [point(N, al, nm) for N, al, nm in PARAMS]


def _pid(p):
    return "chain%da%d%s" % (p["params"]["N"], p["params"]["alpha"], p["params"]["code"])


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
        small = sorted(nm for nm in CHAINS if nm != "cg2")
        lchecked = {nm: lookup_check(nm) for nm in small}
        for nm in small:
            # also as the last group of a full segment of 2^3 rows (followed by the single rows and the next segment)
            lchecked[nm + ":last"] = lookup_check(nm, "last", (7 % chain_params(nm)[0]))
        cchecked = {nm: col_check(nm) for nm in sorted(CHAINS)}
        listed = {nm: listed_check(nm) for (N, al, nm) in PARAMS}
        print(_json.dumps({"mode": "small_case_test", "passed": True, "checked": checked,
                           "lookup_checked": lchecked, "column_checked": cchecked, "listed_checked": listed,
                           "cases": [list(c) for c in SMALL_CASES]}))
    elif mode == "deep_scan":
        part = int(req.get("part", 0))
        f = deep_scan("cg2", part)
        print(_json.dumps({"mode": "deep_scan", "part": part, "findings": len(f), "passed": not f}))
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
