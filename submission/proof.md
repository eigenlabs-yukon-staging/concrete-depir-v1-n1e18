# Two-server XOR PIR with affine subset tables (S = 2^k n / k, W ≈ 2n/k)

> Written against `rules.md` revision 6.4, sections 2 to 8. The scheme is the square two-server XOR scheme of Chor,
> Goldreich, Kushilevitz and Sudan on 4 KiB blocks, with the rows grouped into groups of `k` and every group stored as
> a table of all `2^k` **affine** subset-XORs `C ⊕ (XOR of a subset of its rows)`, the constant `C` being a row of
> the next group. The `k` query bits of a group are the table offset (pure wiring), so a server reads **one block per
> group** and XORs them; the constants cancel between the two servers. Every cost is an exact closed form; `costs.py`
> evaluates it and builds all circuits on small instances to check counts, correctness, privacy and irredundancy.

Notation. `w = 32768 = 2^15` (one block). `[k] = {0, …, k−1}`. ⊕ is XOR; on `w`-bit blocks it is bitwise.
`Dec(d)` is the gate count of the full minterm decoder on `d` variables:

    Dec(0) = Dec(1) = 0,      Dec(d) = 2^d + Dec(⌊d/2⌋) + Dec(⌈d/2⌉)   (d ≥ 2).

(Values: `Dec(2) = 4`, `Dec(3) = 12`, `Dec(4) = 24`, `Dec(7) = 164`, `Dec(8) = 304`, `Dec(15) = 33,236`.)

## 0. The theorem

**Theorem.** Let `N`, `α`, `k` be integers with `α ≥ 2`, `k ≥ 2`, `k` dividing `A = 2^α`, `A ≥ 3k` and `A ≤ N`. Put
`U = ⌈N/A⌉` and `ρ = N − (U−1)·A` (`1 ≤ ρ ≤ A`), and assume `k | ρ` and `ρ ≥ 3k`. Then `k | N`; put `T = N/k`.
There is a two-server PIR scheme for databases of `n0 = w·N` bits with **perfect correctness and perfect privacy**
whose circuits have exactly, for **each** server `j ∈ {1, 2}` (the servers are identical),

| Quantity | Value |
|---|---|
| `S_j` (bits stored) | `w·2^k·T` |
| `R_j` (read nodes) | `T` |
| `B_j` (distinct blocks, worst case) | `T` |
| `U_j` (distinct used stored bits, worst case) | `w·T` |
| `G_A,j` (answer gates) | `w·(T − U)` |
| `G_P,j` (preprocessing gates) | `w·(2^k − 1)·T` |
| `C_q,j`, `C_a,j` (message lengths) | `A`, `w·U` |

and, for the client,

    G_Q = 2·A + Dec(⌊α/2⌋) + Dec(⌈α/2⌉),
    G_R = 3·w·U + 2·U + Dec(15) − 3.

Hence

    W = 2·w·T − w·U,   S = w·2^k·T,   C = A + w·U,   L = G_Q + G_R,   P = w·(2^{k+1} − 1)·T,

with `ε_c = ε_p = 0` (declared `"perfect"`).

**Listed point** (`costs.py`, `PARAMS`): `N = 10^18 / w = 30,517,578,125,000`, `α = 30`, `k = 4`; so `n0 = 10^18`
exactly, `A = 1,073,741,824`, `U = 28,422`, `ρ = 761,745,096 = 4 · 190,436,274 ≥ 12`, `T = 7,629,394,531,250`. It
is used at `n = 10^18` with the padding conversion at `n0 = n` (i.e. as is). Per server:

| `S` | `R = B` | `U` | `G_A` | `G_P` | `C_q` | `C_a` |
|---:|---:|---:|---:|---:|---:|---:|
| 4,000,000,000,000,000,000 | 7,629,394,531,250 | 250,000,000,000,000,000 | 249,999,999,068,667,904 | 3,750,000,000,000,000,000 | 1,073,741,824 | 931,332,096 |

`G_Q = 2,147,483,648 + 2·33,236 = 2,147,550,120`, `G_R = 2,793,996,288 + 56,844 + 33,236 − 3 = 2,794,086,365`.

    W = 499,999,999,068,667,904   S = 4·10^18   C = 2,005,073,920   L = 4,941,636,485   P = 7.75·10^18.

`S = 4n` lies in `[⌈n/2⌉, 1000n]` (§4.3) and in the storage budget `σ = 4` (`S ≤ 4n`); all numbers are below `10^60`.

## 1. The scheme

**Rows, segments, groups.** The database is `x ∈ {0,1}^{n0}`, `n0 = wN`, viewed as `N` blocks
`X_β = (x_{βw}, …, x_{βw+w−1})`, `β ∈ [N]`. Write `β = u·A + s` with row `s = β mod A` and segment
`u = ⌊β/A⌋ ∈ [U]`; segment `u` has the rows `s < r_u` (`r_u = A` for `u < U−1`, `r_{U−1} = ρ`), and
`X_{u,s} = X_{uA+s}`. Since `k | A` and `k | ρ`, segment `u` splits into `G_u = r_u/k ≥ 3` groups
`h ∈ [G_u]` of `k` rows: group `(u, h)` has rows `s = hk + j`, `j ∈ [k]`. There are `T = Σ_u G_u = N/k` groups;
group `(u, h)` gets the table number `τ = u·(A/k) + h` (so `τ` runs through `[T]` in order).

**Stored structure (both servers identical).** For group `(u, h)` let `C_{u,h} = X_{u, h'k}` with
`h' = (h + 1) mod G_u` (row 0 of the next group, cyclically, in the same segment; `h' ≠ h` because `G_u ≥ 3`). The
table of the group is, for every `v ∈ [2^k]` (bit `j` of `v` is `v_j`),

    T_{u,h}[v] = C_{u,h} ⊕ ⊕_{j ∈ [k] : v_j = 1} X_{u, hk+j},

stored as block number `τ·2^k + v`. So `S_j = 2^k · T` blocks `= w·2^k·T` bits, with no gaps.

**Index.** The index `i ∈ [n0]` arrives as `ℓ = ⌈log₂ n0⌉` wires; `o = i mod w` (wires `i_0..i_14`),
`s* = ⌊i/w⌋ mod A` (wires `i_15..i_{14+α}`) and `u* = ⌊i/(wA)⌋` (wires `i_{15+α}..i_{ℓ−1}`, `⌈log₂ U⌉` of them)
are wiring, and `x_i` is bit `o` of `X_{u*,s*}` with `s* < r_{u*}`.

**Query.** The client draws `A` coins `z_0, …, z_{A−1}` and sends `q1 = z` and `q2 = z ⊕ e`, `e_s = [s* = s]`.

**Answer.** For every group `(u, h)` (table `τ`) a server has one read node, at address `τ·2^k + v` where
`v = Σ_j q_{hk+j}·2^j` is the group's `k` query bits read as a binary number: the offset is the wire vector
`(q_{hk}, …, q_{hk+k−1})` (least significant first) and the base is the constant `τ·2^k` (no gates). The answer for
segment `u` is `Ans[u] = ⊕_{h ∈ [G_u]} T_{u,h}[v_{u,h}]`, and the answer is `Ans[0], …, Ans[U−1]`, `w·U` bits.

**Reconstruction.** `d[u] = Ans_1[u] ⊕ Ans_2[u]`; output bit `o` of `d[u*]` (one-hot selection of the bit in every
segment, then a multiplexer tree over segments).

## 2. Correctness

Fix `x`, `i` and `z`, and put `h* = ⌊s*/k⌋`, `j* = s* mod k`. Every segment uses the same query bits, and
`q1`, `q2` differ only at position `s*`; so in every segment the two servers' offsets coincide for every group
`h ≠ h*`, and for `h*` they are `v` and `v ⊕ 2^{j*}`. For `u = u*`:

    d[u*] = ⊕_h (T_{u*,h}[v1_h] ⊕ T_{u*,h}[v2_h]) = T_{u*,h*}[v] ⊕ T_{u*,h*}[v ⊕ 2^{j*}]
          = (C ⊕ ⊕_{v_j=1} X_{u*,h*k+j}) ⊕ (C ⊕ ⊕_{(v⊕2^{j*})_j=1} X_{u*,h*k+j}) = X_{u*, h*k+j*} = X_{u*,s*},

because every other group has `v1_h = v2_h` (equal blocks cancel), the constant `C = C_{u*,h*}` appears once on
each side, and the two subsets differ exactly in `j*`. Group `h*` exists in segment `u*` since `s* < r_{u*}`. So
`out = bit o of X_{u*,s*} = x_i` for every database, index and coin string: **correctness is perfect**.

## 3. Privacy

Servers have no coins and their structures do not depend on the index; a server's view is a function of its query.
`q1 = z` is uniform on `{0,1}^A`; `q2 = z ⊕ e` is uniform for every fixed `e`. Both views have the same distribution
for every two indices: **privacy is perfect**.

## 4. Circuits and exact counts

A gate is any function of at most two bits (cost 1); wires, fan-out and constants are free. Negations are absorbed
into the consuming gate's table; no circuit has a NOT gate, a constant input, two equal inputs, or two gates with the
same table and inputs (checked by the builder), so each listed gate is counted once.

### 4.1 Preprocessing: `G_P,j = w·(2^k − 1)·T`

For each group and each bit position `b ∈ [w]`, entry `v = 0` is the wire `C_{u,h,b}` (no gate); for `v ≥ 1` with
top set bit `t`, `T[v]_b = T[v − 2^t]_b ⊕ x(row hk + t, bit b)`: one XOR. That is `2^k − 1` gates per group and bit,
`G_P = w(2^k − 1)T`, and `P_j = S_j + G_P,j = w(2^{k+1} − 1)T`. No two of these gates have the same inputs: within a
table the first input `T[v − 2^t]` differs; across tables the row inputs differ, and a single-bit entry
`C_{u,h} ⊕ X_{u,hk+t}` of table `h` cannot equal one of table `h'` because `C_{u,h} = X_{u,(h+1)k}` and
`G_u ≥ 3` (for `G_u = 2` the entries `X_{1·k} ⊕ X_{0}` of both tables would coincide; this is why the theorem asks
for `ρ ≥ 3k` and `A ≥ 3k`).

### 4.2 Answer: `R_j = B_j = T`, `U_j = wT`, `G_A,j = w(T − U)`

One read node per group: `R_j = T`. Different groups have disjoint address ranges `[τ2^k, (τ+1)2^k)`, so the `T` read
nodes always address `T` distinct blocks: `B_j = T` on every execution. All addresses are below `2^k T = S_j / w`;
adding the base never wraps. Every bit of every block read feeds an XOR gate or an answer output, so `U_j = wT`.
Segment `u` XORs `G_u` blocks bitwise: `w(G_u − 1)` gates; summing, `G_A,j = w(T − U)`. `C_q,j = A`, `C_a,j = wU`.
So `W_j = wT + w(T − U)`.

### 4.3 Query: `G_Q = 2A + Dec(⌊α/2⌋) + Dec(⌈α/2⌉)`

`q1` is the coin wires (no gate). The full decoder of the `α` wires of `s*` (split into the low `⌊α/2⌋` and high
`⌈α/2⌉` wires; recursive minterm decoders, `d = 0` the constant 1, `d = 1` the two literals, `d ≥ 2` one AND per
minterm of a high and a low sub-minterm) costs `Dec(α) = 2^α + Dec(⌊α/2⌋) + Dec(⌈α/2⌉)` gates and outputs
`e_s = [s* = s]` for all `s ∈ [A]`; then `q2_s = z_s ⊕ e_s`, `A` gates.

### 4.4 Reconstruction: `G_R = 3wU + 2U + Dec(15) − 3`

`d[u]_b = Ans_1[u]_b ⊕ Ans_2[u]_b` (`wU` gates); the full decoder of `o` (`Dec(15)`, outputs `e'_b = [o = b]`);
`y_u = ⊕_b (e'_b ∧ d[u]_b)` (`w` ANDs and `w − 1` XORs per segment); and the multiplexer tree of
`reference_circuits.build_mux_tree` shape over `y_0..y_{U−1}` indexed by the wires of `u*` (`3(U − 1)` gates, each
multiplexer `a ⊕ (t ∧ (a ⊕ b))`). Total `wU + Dec(15) + U(2w − 1) + 3(U − 1) = 3wU + 2U + Dec(15) − 3`.

## 5. No padding (§5)

1. **Stored bits.** Every table entry `v` of every group is read (and fed to an XOR or an output) whenever the
   group's query bits equal `v`, which happens for some query; there are no gaps, headers or unused copies. (No two
   stored blocks are equal for all databases: entries of one table differ in their row subsets, and entries of
   different tables involve different rows.)
2. **Message bits.** Every query bit `q_s` changes the address of the read of its group in segment 0 (which has all
   `A` rows), hence the answer for some database. Every answer bit enters the reconstruction and is selected for some
   index. No message bit equals another bit of the same message on every execution.
3. **Gates.** No gate can be replaced by a constant or one of its inputs (possibly negated) without changing an output
   on some execution: preprocessing gates produce stored bits (outputs of the preprocessing circuit) that depend on
   both inputs; answer XORs combine blocks of different tables; the client's gates are as in the analysis of
   `G_Q`, `G_R`. `costs.py` checks this mechanically (§6) for every gate of all circuits, comparing all outputs
   (stored structure, both queries, both answers and the output bit).
4. **Static duplicate reads.** None: different read nodes address disjoint ranges.
5. **Error-only subcircuits.** None; both errors are zero.

## 6. Cost script and small-case test

`costs.py` (standard library, exact integers) evaluates exactly the closed forms of §0 (`closed_form`, `point`)
and lists the native point `PARAMS = [(30,517,578,125,000, 30, 4)]`, printed in the `depir_point` format by
`{"mode": "size", "k": 18}`. No count is procedure-defined. As an independent check, `costs.py` builds the
preprocessing, query, answer and reconstruction circuits for a generic block width `ω = 2^κ` (the theorem is
`κ = 15`) and `small_case_test()` (`{"mode": "small_case_test", "k": 18}`, about 20 s) asserts on 9 cases
`(N, α, k, κ)` ∈ {(8,3,2,1), (14,3,2,1), (22,3,2,1), (14,3,2,2), (8,3,2,3), (16,4,4,1), (28,4,4,1), (44,4,4,1),
(60,4,2,1)}:

- the built gate counts equal `G_P`, `G_Q`, `G_A`, `G_R` (with `ω`, `κ` for `w`, 15), the stored length equals `S`,
  and the message lengths equal `C_q`, `C_a`;
- the read nodes and worst-case distinct blocks / used bits equal `R`, `B`, `U` (every query enumerated for `A ≤ 16`);
- privacy: for every index (cases with `A ≤ 8`), `q1 = z` and `q2` takes each value of `{0,1}^A` exactly once;
- correctness on every index for the zero database, every unit database and 8 random databases, with the zero,
  all-ones and 14 random coin strings. For fixed index and coins, every circuit is XOR-linear in the data (the
  client's ANDs combine answer bits with index-derived wires only), so the unit databases prove it for all databases;
- the single-gate ODC scan finds nothing (replacement by `{0, 1, a, ¬a, b, ¬b}`, all outputs compared, over all
  indices, the zero, all-ones and 12 random databases and 6 coin strings; testing a subset of executions can only
  over-report).

The cases cover `k = 2, 4`, `U = 1, 2, 3, 4`, partial and full last segments, `α = 3, 4`, `κ = 1, 2, 3` (all decoder
recursion branches) and odd-sized multiplexer trees.

## 7. Relation to published work

- **Source.** Chor–Goldreich–Kushilevitz–Sudan's two-server square scheme (FOCS 1995 / JACM 1998). Storing XORs of
  subsets of rows to cut server work is the preprocessing idea of Beimel, Ishai and Malkin ("Reducing the servers'
  computation in private information retrieval: PIR with preprocessing", CRYPTO 2000), there with Θ(n/log n) work.
- **What is new here.** (i) The **affine** tables `C ⊕ subset-XOR` with `C` a row of the next group: the `v = 0`
  entry is a genuine data block (no stored zero block), the group's `k` query bits are the read offset with no
  address gates, and the constants cancel between the two servers. (ii) Exact circuits and gate counts on 4 KiB
  blocks, and the parameters (`α = 30`, `k = 4`: exactly `S = 4n`, `W ≈ n/2`). The same theorem gives `S = 2n`,
  `W ≈ n` at `k = 2` and `S = 32n`, `W ≈ n/4` at `k = 8`.
