# Two-server cube PIR with cancelling default reads (C ≈ 6.3·10^6, L ≈ 1.9·10^7 at n = 10^18)

> Written against `rules.md` revision 6.4, sections 2 to 8. The scheme is the classic two-server **cube** scheme of
> Chor, Goldreich, Kushilevitz and Sudan (covering codes, dimension 3, two servers at the corners `000` and `111`
> of the cube `{0,1}^3`, each simulating its Hamming ball of radius 1). Communication and client work are
> `Θ(n^{1/3})`. On the server side the selections by two of the three coordinates are made by **read addresses**
> ("cancelling default reads", as in my submission a4ad8a8b): an unselected slot re-reads a default block instead of
> being masked by AND gates, and the default blocks cancel between the servers by a parity asymmetry. The third
> coordinate runs inside the 4 KiB blocks and is selected by AND gates.
>
> Every count below is an exact closed form. `costs.py` evaluates them and also builds every circuit on small
> instances to check counts, correctness, privacy and irredundancy.

Notation. ⊕ is XOR; on bit vectors it is bitwise. `|v|` is the Hamming weight. For a set `A` and an element `a`,
`A ⊕ {a}` is the symmetric difference. `Dec(d)` is the gate count of the full minterm decoder on `d` variables:

    Dec(0) = Dec(1) = 0,      Dec(d) = 2^d + Dec(⌊d/2⌋) + Dec(⌈d/2⌉)   (d ≥ 2),      Dec(10) = 1,120.

## 0. The theorem

**Parameters.** Integers `κ ≥ 1`, `γ ≥ 0`, `β ≥ 1`, `λ ≥ 1`. Put `w = 2^κ` (block size; the rules fix `w = 2^15`,
so every listed point has `κ = 15`; smaller `κ` is used only by the small-case test), `c1 = 2^γ`, `l1 = c1·w`,
`l2 = 2^β`, `l3 = 2^λ`, `n0 = l1·l2·l3`, `N = c1·l2·l3 = n0/w` blocks, `b1 = κ + γ` (so `l1 = 2^{b1}`).

**Theorem.** For these parameters there is a two-server PIR scheme for databases of `n0` bits with **perfect
correctness and perfect privacy** whose circuits have the following costs. All are exact, except `B_j` and `U_j`,
which are claimed as proven upper bounds (rules §4.1 allows this for these execution-dependent quantities).

| Quantity | Server 1 | Server 2 |
|---|---|---|
| `S_j` | `n0` | `n0` |
| `R_j` | `2N − c1` | `2N − c1·(l2 + l3)` |
| `B_j` (proven upper bound) | `≤ N` | `≤ N` |
| `U_j` (proven upper bound) | `≤ n0` | `≤ n0` |
| `G_A,j` | `w·(2N − c1(l2 + l3)) + Σ` | `w·(2N − 2c1(l2 + l3)) + Σ` |
| `G_P,j` | `0` | `0` |
| `C_q,j` | `l1 + (l2 − 1) + (l3 − 1)` | same |
| `C_a,j` | `l1 + l2 + l3` | same |

with `Σ = l1·(2l3 − 1) + l2·(2l1 − 1) + l3·(2l1 − 1) + (l3 − 2)`, and for the client

    G_Q = Q1(b1) + Q0(β) + Q0(λ),
        Q1(1) = 2,  Q1(b) = 2·2^b + Dec(⌊b/2⌋) + Dec(⌈b/2⌉)            (b ≥ 2),
        Q0(1) = 1,  Q0(b) = 2·(2^b − 1) + Dec(⌊b/2⌋) + Dec(⌈b/2⌉)      (b ≥ 2);
    G_R = (l1 + l2 + l3) + M(l1, 1) + M(l2, 1) + M(l3, 1) + 2 = 4·(l1 + l2 + l3) − 7,

where `M(k, 1) = 3(k − 1)` is the reference multiplexer tree (rules §4, `build_mux_tree`).

**Listed point** (`κ = 15`, `γ = 5`, `β = λ = 20`: `l1 = l2 = l3 = 2^20`, `n0 = 2^60 = 1,152,921,504,606,846,976`,
`N = 2^45`), at grid size `n = 10^18` by the pad conversion (§5.1: the database is padded with zeros to `n0`):

| | Server 1 | Server 2 |
|---|---:|---:|
| `R_j` | 70,368,744,177,632 | 70,368,677,068,800 |
| `B_j ≤` | 35,184,372,088,832 | 35,184,372,088,832 |
| `U_j ≤` | 1,152,921,504,606,846,976 | 1,152,921,504,606,846,976 |
| `G_A,j` | 2,305,847,407,258,107,902 | 2,305,845,208,234,852,350 |
| `C_q,j`, `C_a,j` | 3,145,726, 3,145,728 | same |

`G_Q = 6,298,172` (`Q1(20) = 2,099,392`, `Q0(20) = 2,099,390`), `G_R = 12,582,905`. Scores:

| W | S | C | L | P |
|---:|---:|---:|---:|---:|
| 4,611,690,416,470,753,278 | 1,152,921,504,606,846,976 | 6,291,454 | 18,881,077 | 1,152,921,504,606,846,976 |

`W = 32768·R_1 + G_A,1` (server 1 is the maximum). The protected checker `checkers/depir_point.py` reproduces these
five numbers from the size-mode output.

## 1. The scheme

**Index and layout.** The index `i ∈ [0, n0)` has `b1 + β + λ` wires, LSB first. Its fields are
`i1 = i mod l1` (the low `b1` wires: `o = i mod w` and then the chunk `c`), `i2` (the next `β` wires) and `i3`
(the top `λ` wires), so `i = i1 + l1·(i2 + l2·i3)` and `i1 = o + w·c`. Write `x[i1, i2, i3] = x_i`. The data
structure is the database **verbatim** (`S_j = n0`, no preprocessing gates). Block number `(i3·l2 + i2)·c1 + c` holds
the `w` bits `x[c·w + o, i2, i3]`, `o < w`. Indeed its bit `o` is bit position `w·((i3 l2 + i2) c1 + c) + o = i`. Write
`blk(c, i2, i3)` for that block.

**Query.** The coins are `z1 ∈ {0,1}^{l1}`, `z2 ∈ {0,1}^{l2−1}` (positions `1..l2−1`) and `z3 ∈ {0,1}^{l3−1}`
(positions `1..l3−1`).

- `q1 = (z1, z2, z3)`.
- `q2 = (z1 ⊕ e_{i1}, z2 ⊕ e'_{i2}, z3 ⊕ e'_{i3})`, where `e_v` is the unit vector of position `v`. `e'_v` is the
  same restricted to positions `≥ 1`, so it is zero when `v = 0`.

Server `j` receives `(s1, s2, s3) = q_j`.

**Implicit element 0.** For server `j`, define the sets

    T1 = {v : s1_v = 1},
    T2 = {v ≥ 1 : s2_v = 1} ∪ ({0} if τ2 = 1),   τ2 = (l2 − 1 − |s2| + [j = 1]) mod 2,
    T3 = {v ≥ 1 : s3_v = 1} ∪ ({0} if τ3 = 1),   τ3 = (l3 − 1 − |s3| + [j = 1]) mod 2.

Since `l3` is even, `τ3 = |s3| mod 2` for server 1 and `1 ⊕ (|s3| mod 2)` for server 2.

**Answer of server `j`.**

1. **Pass Y (coordinate 2 by addresses).** For every chunk `c < c1` and every `i3 < l3`:
   - for each slot `i2 ∈ [1, l2)`, one read node at address `blk(c, 0, i3) + s2_{i2}·(i2·c1)`, which reads
     `blk(c, i2, i3)` if `s2_{i2} = 1` and the default `blk(c, 0, i3)` otherwise;
   - server 1 has one more read node at the constant address `blk(c, 0, i3)`.

   `Y[c, i3]` (`w` bits) is the bitwise XOR of these blocks, a chain of XOR gates.
2. **Pass V (coordinate 3 by addresses).** For every `c` and every `i2 < l2`:
   - for each slot `i3 ∈ [1, l3)`, one read at `blk(c, i2, 0) + s3_{i3}·(i3·l2·c1)`;
   - server 1 has one more block `blk(c, i2, 0)`: for `i2 ≥ 1` a read node at that constant address; for `i2 = 0`
     the block is `blk(c, 0, 0)`, which pass Y already read at a constant address (its default read of `(c, i3 = 0)`),
     so that read node's output is used again and no second read node addresses it.

   `V[c, i2]` is the XOR of these blocks.
3. **Indicator of `T3`.** `t3_v = s3_v` for `v ≥ 1`. `t3_0 = τ3` is a chain of `l3 − 2` XORs over `s3_1..s3_{l3−1}`.
   Server 2 uses it negated, which is absorbed into the consuming AND gates.
4. **Outputs** (`l1 + l2 + l3` bits):

        b1[c·w + o] = ⊕_{i3 < l3} (t3_{i3} ∧ Y[c, i3]_o)            (l1 bits),
        b2[i2]      = ⊕_{c, o}    (s1_{c w + o} ∧ V[c, i2]_o)        (l2 bits),
        b3[i3]      = ⊕_{c, o}    (s1_{c w + o} ∧ Y[c, i3]_o)        (l3 bits).

**Read addresses.** Each address is the constant base plus an offset vector whose wire `k` is the query bit `s2_{i2}`
(resp. `s3_{i3}`) if bit `k` of the constant `i2·c1` (resp. `i3·l2·c1`) is 1, and constant 0 otherwise. Its value is
the query bit times that constant: pure wiring, no gate, and no wrap. Every address is
`(i3 l2 + i2') c1 + c` with `i2' ∈ {0, i2}` (resp. with `i3' ∈ {0, i3}`). It therefore lies in `[0, N) = [0, ⌈S_j/w⌉)`
on every execution.

**Reconstruction.** For each coordinate `d`:
- `d_d = a1_d ⊕ a2_d`, bitwise over that coordinate's part of the two answers (`l_d` XORs);
- `y_d = d_d[i_d]`, by the reference multiplexer tree `build_mux_tree` selected by the wires of `i_d`
  (`M(l_d, 1) = 3(l_d − 1)` gates).

The output is `y_1 ⊕ y_2 ⊕ y_3` (2 XORs).

## 2. Correctness

**Lemma 1 (sets).** Let `T_d` be server 1's sets and `T'_d` server 2's. Then `T'_d = T_d ⊕ {i_d}` for `d = 1, 2, 3`.

*Proof.* `d = 1`: `s1' = s1 ⊕ e_{i1}`. For `d ∈ {2, 3}` and `i_d ≥ 1`, positions `≥ 1` differ exactly at `i_d`, and
`|s'| = |s| ± 1`. So `τ' = (l − 1 − |s| ∓ 1) mod 2 = (l − |s|) mod 2 = τ`, and element 0 is in both or in neither.
For `i_d = 0`, `s' = s` and `τ' = τ ⊕ 1`: only element 0 differs. ∎

**Lemma 2 (answers).** For server `j` with sets `T1, T2, T3`:
`Y[c, i3] = ⊕_{i2 ∈ T2} blk(c, i2, i3)`, `V[c, i2] = ⊕_{i3 ∈ T3} blk(c, i2, i3)` and `t3_v = [v ∈ T3]`. Hence,
writing `F(A1, A2, A3) = ⊕_{(a1, a2, a3) ∈ A1 × A2 × A3} x[a1, a2, a3]`:

    b1[v] = F({v}, T2, T3),     b2[v] = F(T1, {v}, T3),     b3[v] = F(T1, T2, {v}).

*Proof.* In pass Y, block `blk(c, i2, i3)` with `i2 ≥ 1` is read once if `s2_{i2} = 1` and not otherwise. The default
`blk(c, 0, i3)` is read once per zero of `s2` (that is `l2 − 1 − |s2|` times), plus once for server 1. Its coefficient
is therefore `τ2 = [0 ∈ T2]`. Pass V is the same with coordinate 3. `t3_0 = τ3 = [0 ∈ T3]` by construction (§1,
using that `l3` is even). The three formulas follow from the definitions in §1. ∎

**Theorem (correctness).** The output equals `x_i` on every execution.

*Proof.* `F` is linear in each argument under symmetric difference. By Lemmas 1 and 2,

    b1(1)[i1] ⊕ b1(2)[i1] = F(i1, T2, T3) ⊕ F(i1, T2 ⊕ i2, T3 ⊕ i3)
                          = F(i1, i2, T3) ⊕ F(i1, T2, i3) ⊕ F(i1, i2, i3),
    b2(1)[i2] ⊕ b2(2)[i2] = F(i1, i2, T3) ⊕ F(T1, i2, i3) ⊕ F(i1, i2, i3),
    b3(1)[i3] ⊕ b3(2)[i3] = F(i1, T2, i3) ⊕ F(T1, i2, i3) ⊕ F(i1, i2, i3),

where `i_d` stands for `{i_d}` and `T_d` are server 1's sets. Each mixed term appears exactly twice and cancels.
`F(i1, i2, i3) = x_i` appears three times. So `y_1 ⊕ y_2 ⊕ y_3 = x_i`. ∎

This is the cube identity of CGKS. Server 1 (corner `000`) answers the three neighbours `100, 010, 001` for every
value of the unknown coordinate, server 2 (corner `111`) the neighbours `011, 101, 110`, and the two corners' own
answers occur an even number of times and cancel.

## 3. Privacy

`q1 = z` is uniform and independent of `i`. `q2 = z ⊕ (e_{i1}, e'_{i2}, e'_{i3})` is a fixed shift of a uniform
vector, hence uniform for every `i`. Each server's view is independent of `i`: **perfect privacy** (`ε_p = 0`).
`costs.py` checks exhaustively, for every index of every small case with at most 10 query bits, that `q1 = z` and that
`q2` takes every value exactly once over the coins.

## 4. Exact counts

### 4.1 Storage and preprocessing

The structure is the database verbatim. `S_j = n0`, `G_P,j = 0`, `P = S`.

### 4.2 Reads, distinct blocks, used bits

- **Reads.** Pass Y has `c1·l3·(l2 − 1)` slot reads, and server 1 has `c1·l3` more. Pass V has `c1·l2·(l3 − 1)` slot
  reads, and server 1 has `c1·(l2 − 1)` more: its default block for `i2 = 0` is pass Y's constant read of
  `blk(c, 0, 0)`, reused. So `R_1 = 2N − c1` and `R_2 = 2N − c1(l2 + l3)`.
- **Distinct blocks, used bits (upper bounds).** The structure has `N` blocks, so `B_j ≤ N`. Each of them has `w`
  bits, so `U_j ≤ w·N = n0`. These are claimed as proven upper bounds. Both also satisfy `B_j ≤ R_j` and
  `U_j ≤ S_j`. For server 1 the bound `B_1 = N` is attained, at `s2 = 1…1`. For server 2, block `blk(c, 0, 0)` may
  never be read together with all the others, so only the bound is claimed.

### 4.3 Answer gates `G_A,j`

- **Pass Y.** For each `(c, i3)`, the XOR of its blocks costs `w·(reads − 1)` gates: `w·(l2 − 1)` for server 1 and
  `w·(l2 − 2)` for server 2. If `l2 = 2`, server 2 has a single read and no gate.
- **Pass V.** Likewise `w·(l3 − 1)` for server 1 and `w·(l3 − 2)` for server 2 per `(c, i2)`.

  In total the XOR gates of both passes cost `w·(2N − c1(l2 + l3))` for server 1 and `w·(2N − 2c1(l2 + l3))` for
  server 2. The reused block still enters one XOR in each pass.
- **`b1`.** Each of the `l1` bits takes `l3` ANDs and `l3 − 1` XORs: `l1(2l3 − 1)`.
- **`b2`, `b3`.** Each bit takes `l1` ANDs and `l1 − 1` XORs: `l2(2l1 − 1)` and `l3(2l1 − 1)`.
- **`t3_0`.** `l3 − 2` XORs (none when `l3 = 2`, where `t3_0 = s3_1`, possibly negated, absorbed).

So `G_A,1 = w·(2N − c1(l2 + l3)) + Σ` and `G_A,2 = w·(2N − 2c1(l2 + l3)) + Σ`, as in the table in §0. No NOT gate is used:
negations of literals are absorbed into the consuming two-input gate.

### 4.4 Query `G_Q`

- **Coordinate 1** (all `l1` positions sent). The `b1` index wires are split into the low `⌊b1/2⌋` and the high
  `⌈b1/2⌉`. A full decoder of each half costs `Dec(⌊b1/2⌋) + Dec(⌈b1/2⌉)`. Then each position `v` takes one AND of a
  low and a high minterm and one XOR with `z1_v`: `2·2^{b1}`. For `b1 = 1` the two minterms are the literals `¬i`,
  `i`, and only the 2 XORs remain.
- **Coordinates 2 and 3** (positions `1..l − 1` sent). The same, for the `l − 1` positions `v ≥ 1`:
  `2(l − 1) + Dec(⌊b/2⌋) + Dec(⌈b/2⌉)`. All half minterms are still used: low minterm 0 by `v = 2^{⌊b/2⌋}` and
  high minterm 0 by `v = 1`. For `b = 1`, one XOR `z_1 ⊕ i`.

### 4.5 Reconstruction `G_R`

`l1 + l2 + l3` XORs, three reference multiplexer trees of `3(l_d − 1)` gates, and 2 XORs:
`G_R = 4(l1 + l2 + l3) − 7`.

### 4.6 Communication

`C_q = l1 + (l2 − 1) + (l3 − 1)`, `C_a = l1 + l2 + l3` per server.

## 5. No padding (§5)

1. **Stored bits.** Every block is read by some read node on some execution: by its slot in pass Y when
   `s2_{i2} = 1`, or as a default. Every bit of every read block feeds an XOR gate or an AND gate. There are no gaps or
   headers.
2. **Message bits.**
   - Every query bit `s2_v` (`v ≥ 1`) and `s3_v` changes a read address. Every `s1_v` gates `b2` and `b3`. Every `s3_v`
     also gates `b1`. So every query bit changes the answer for some database.
   - Every answer bit enters the reconstruction XOR and is selected for some index. No message bit equals another, or
     a constant, on every execution.
3. **Gates.**
   - **Query.** Each XOR `z_v ⊕ [i = v]` depends on both inputs.
     - Each top AND of two half minterms is 1 at exactly one index. It differs from each of its inputs at another
       index (all `2^b` values are valid, since `l_d` is a power of two), and it is not constant.
     - Each internal decoder gate changes some half minterm at some half input. That changes the full minterm at the
       index built from it, which is valid because the coordinate ranges are full powers of two (no range
       don't-cares).
     - Position 0 of coordinates 2 and 3 is not sent, and every half minterm is still used (§4.4).
   - **Answers.**
     - Each XOR of two blocks has both inputs nonzero for some database, and its result reaches an output: through
       `b3` with `s1 ≠ 0`, and through `b1` with `t3_{i3} = 1` (pass Y); through `b2` (pass V).
     - Each AND `s1 ∧ V` (or `t3 ∧ Y`, `s1 ∧ Y`) is 1 only when both inputs are 1, which happens on some execution, and
       differs from each input on another.
     - The parity chain for `t3_0` changes `b1` whenever `Y[c, 0] ≠ 0`.
   - **Reconstruction.** The `l1 + l2 + l3` XORs and the final 2 XORs depend on both inputs. The multiplexer trees are
     the challenge's reference circuits (exempt, rules §5).
   - **Mechanical check.** `costs.py` tests irredundancy mechanically (§6). For every live gate of the query, both
     answers and the reconstruction, it tries the replacements `{0, 1, a, ¬a, b, ¬b}` and compares all outputs of the
     whole scheme over the small-case executions. It also checks that no live gate equals, on every execution, a
     constant or any other existing non-descendant wire, or its negation (the full kind-3 test).
4. **Static duplicate reads.**
   - Server 1's constant reads are the pass-Y defaults `blk(c, 0, i3)` and the pass-V defaults `blk(c, i2, 0)` for
     `i2 ≥ 1`. These are pairwise different blocks: the pass-V default of `blk(c, 0, 0)` is not a separate read node.
   - `costs.py` scans every pair of read nodes in each answer circuit over the small-case executions and finds none
     that addresses the same block on every execution.

   Otherwise, two read nodes address the same block only dynamically:
   - in pass Y, slot `(c, i2, i3)` with `s2_{i2} = 0` and the default (or another empty slot) of the same `(c, i3)`;
   - in pass V, likewise;
   - and a pass-Y read with a pass-V read, when, e.g., the pass-Y slot `(c, i2, i3)` (`i2 ≥ 1`, `s2_{i2} = 1`) and the
     pass-V slot `(c, i2, i3)` (`i3 ≥ 1`, `s3_{i3} = 1`) both select it. For other query bits they address different
     blocks.

   There is no static duplicate.
5. **Error-only subcircuits.** None; both errors are zero.

## 6. Cost script and small-case test

`costs.py` (standard library, exact integers) evaluates the closed forms of §0 (`closed_form`, `point`).
`{"mode": "small_case_test"}` runs `small_case_test()` (about 22 s) over 13 cases `(κ, γ, β, λ)`. They cover
`b1 = 1, 2, 3`, `β = 1, 2, 3`, `λ = 1, 2, 3`, `c1 ∈ {1, 2, 4}`, and every branch of the builders (the `b = 1`
special cases of `Q1` and `Q0`, the single-read pass of server 2 when `l2 = 2` or `l3 = 2`, the empty parity chain).
For each case it:

1. builds the query, both answer circuits and the reconstruction circuit with the same code as for the listed point,
   and checks that their live gate counts equal `G_Q`, `G_A,1`, `G_A,2` and `G_R`. It also checks that the number of
   read nodes equals `R_j` and that the message lengths equal `C_q` and `C_a`;
2. computes the worst-case distinct blocks over every query (all queries when the query has at most 14 bits) and
   checks `B_j ≤ N` and `U_j ≤ n0`;
3. checks privacy exhaustively when the query has at most 10 bits (§3);
4. checks correctness for every index, with all coins (at most 6 query bits) or 16 coin strings, on the zero database,
   every unit database and 6 random databases. The answers are XOR-linear in the database, so the unit databases
   alone prove correctness for every database;
5. runs a single-gate ODC scan: every live gate of every circuit is replaced by `{0, 1, a, ¬a, b, ¬b}` and all outputs
   of the whole scheme (both queries, both answers, reconstruction) are compared over 10 databases × every index ×
   all coins (or 26 coin strings). Any flagged replacement is re-tested on 12 fresh databases × 64 coin strings. The
   test fails if a replacement survives. None does.
6. runs the equivalent-wire scan of every circuit (no live gate equals a constant or another existing non-descendant
   wire, or its negation, on every execution) and the static-duplicate-read scan of both answer circuits. Flagged
   items are re-tested on 30 fresh databases and more coins, and none survives. The duplicate-read scan detects the
   duplicate of my first version (see the note).

`{"mode": "size", "k": 18}` prints the native point and the pad candidate (`nominations` is empty).

## 7. Relation to published work

- The scheme is the two-server cube scheme of B. Chor, O. Goldreich, E. Kushilevitz, M. Sudan, *Private Information
  Retrieval* (FOCS 1995; J. ACM 1998), from the covering-code construction (2 servers covering `{0,1}^3` with radius
  1), with communication `O(n^{1/3})`.
- What is new here is the concrete circuit realisation and its exact costs:
  - the selections by two of the three coordinates use read addresses with a parity-cancelling default block
    (from my a4ad8a8b) instead of AND gates;
  - element 0 of `T2` and `T3` is implicit (one bit fewer each);
  - the block-internal coordinate is selected by AND gates;
  - the reconstruction uses the reference multiplexer trees.
- Compared with my square-scheme points (C ≈ 2·10^9, L ≈ 4.9·10^9), this point has about 320× less communication and
  about 260× less client work, for about 2.3× more server work and 1.15× more storage.
