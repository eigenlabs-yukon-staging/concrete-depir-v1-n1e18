# Two-server XOR PIR with chained covering-code tables and cancelling default reads (W ≈ 0.588·n within S ≤ 2n)

> Written against `rules.md` revision 6.4, sections 2 to 8. This extends my covering-code submission 633bc601
> (W ≈ 0.667·n at S ≤ 2n), which built on the cancelling default reads of a4ad8a8b. The query, reconstruction,
> segment layout, odd extension and default cancellation are unchanged. The difference is the code and its lookup
> circuit.
>
> - **Chained code.** A group now has `m = 34` rows, made of three components: a `[23, 11]` radius-4 code on rows
>   0..11 (the code of 633bc601) and two binary Golay codes `[23, 12]` (radius 3), on rows 12..22 and 23..33.
> - **Junction columns.** Adjacent components share one *junction column*: the sum of one column of the left
>   component and one column of the right component. This saves one stored column per junction. A group therefore
>   stores `K + 1 = 68 = 2m` blocks (S ≤ 2n), and every 34-bit pattern is the sum of at most `R = 10` stored columns:
>   `R/m = 0.294`, against `1/3` for 633bc601.
> - **Decision.** Taken separately, the three components need `4 + 3 + 3 = 10` reads but `23 + 23 + 23 = 69` columns.
>   With junctions there are 67 columns, and a small decision (whether to use each junction) keeps the read count
>   at most 10 for every pattern.
> - **Lookup circuit.** The group's lookup circuit outputs the 10 read offsets. It has five stages:
>   1. minterm decoders per component;
>   2. class wires;
>   3. the decision netlist, synthesized on the class wires and pruned to an irredundant circuit by an exact check;
>   4. column indicators;
>   5. two-sided threshold compaction into the 10 slots.
>
>   It has `Lam = 72,094` gates and is built once per group index and shared by all segments. At `w`-bit blocks it
>   is negligible: `G_max·Lam ≈ 2.3·10^12` against `w·R ≈ 2.9·10^17`.

Notation. As in 633bc601: `w = 32768 = 2^15`, ⊕ is XOR (bitwise on blocks), `|v|` is the Hamming weight.
`Dec(d)` is the gate count of the full minterm decoder on `d` variables: `Dec(0) = Dec(1) = 0`,
`Dec(d) = 2^d + Dec(⌊d/2⌋) + Dec(⌈d/2⌉)`, and `Dec(15) = 33,236`.

## 0. The theorem

**Chains.** A chain is a list of 2 or 3 components `(m_i, cols_i, jl_i, jr_i)`:
- `m_i ≥ 2` rows;
- `cols_i`: distinct nonzero vectors of `GF(2)^{m_i}`;
- `jl_i` / `jr_i`: indices into `cols_i` of its left / right junction column (`None` exactly at the left / right
  end; `jl_i ≠ jr_i`).

Component `i` occupies the group rows `sh_i .. sh_i + m_i − 1` (`sh_0 = 0`, `sh_{i+1} = sh_i + m_i`), and
`m = Σ m_i`. Its **rest columns** are its columns other than `jl_i, jr_i`. **Junction** `t` (between components `t`
and `t+1`) is the vector `J_t = cols_t[jr_t] (on component t's rows) + cols_{t+1}[jl_{t+1}] (on component t+1's rows)`.

**Frame.** The group's stored blocks are at offsets `0..K`:
- offset 0 is a copy of `D`;
- then, for `i = 0, 1, ...`, the rest columns of component `i` in index order, followed by junction `i` if `i` is not
  the last component.

So `K = Σ_i (|cols_i| − [jl_i ≠ None] − [jr_i ≠ None]) + (#components − 1)`. Offset `o ≥ 1` stores the vector
`h_o` (a rest column shifted to its component's rows, or a junction), odd-extended by `D` when `|h_o|` is even
(`form_of` in `costs.py`).

**The table function `T(x)`.** Fix `x ∈ GF(2)^m` and write `x_i` for its component-`i` part.

1. *Configurations.* A configuration of component `i` is the pair `(l, r)` of the junction bits on its two sides
   (absent sides are 0).
2. *Rest decomposition.* `y_i(x_i, l, r) = x_i ⊕ l·cols_i[jl_i] ⊕ r·cols_i[jr_i]`. `rest_table` gives the fewest rest
   columns summing to `y_i`, with ties broken by the lexicographically least increasing index tuple. It exists when
   the rest columns span `GF(2)^{m_i}`.
3. *Counts and classes.* `count_i(x_i, l, r) = |rest(y_i)| + r`; the right junction is counted by its left component.
   The **profile** of `x_i` is the vector of its counts over all configurations. The **class** `k_i(x_i)` is the index
   of the profile in the sorted list of distinct profiles. The total read count `Σ_i count_i` depends only on the class
   tuple `(k_i)` and the junction bits.
4. *Radius.* `R = max over class tuples of min over junction vectors of the total`; this is `chain_R`.
5. *Decision.* The junction bits `j(k)` are the outputs of the pruned decision netlist (§1.4, stage 3), evaluated
   on the class tuple. `check_decision` verifies over all class tuples that the total is at most `R`.
6. *Read set.* The set `I(x)` of offsets: the rest columns of every component under its configuration from `j(k)`,
   plus junction `t` when `j_t = 1`.
7. *Slots.* The frame splits into a left part, offsets `1..e_L`, and a right part, offsets `e_L+1..K`. `e_L` is the
   offset of the last junction, so the right part is the last component's rest columns.
   - The offsets of `I(x)` in the left part fill slots `1, 2, ...` in increasing order.
   - Those in the right part fill slots `R, R−1, ...` in decreasing order.
   - The remaining slots hold 0.
   - Since `|I(x)| ≤ R`, the two fillings never meet. `T(x)` is this `R`-tuple (`entries` in `costs.py`).

**Listed chain `cg2`** (`m = 34`, `K = 67`, `R = 10`):
- component 0: `m_0 = 12`, the 23 columns of the `[23, 11]` radius-4 code of 633bc601, right junction column index 0
  (row 0);
- component 1: `m_1 = 11`, the binary Golay code, columns `x^i mod g(x)` for `g = x^11+x^10+x^6+x^5+x^4+x^2+1`,
  `i = 0..22`. Left junction column index 0 (its row 0, group row 12), right junction column index 1 (group row 13);
- component 2: `m_2 = 11`, the same Golay code, left junction column index 0 (group row 23).

The junctions are `J_0` = rows {0, 12} and `J_1` = rows {13, 23}, at offsets 23 and 45. There are 18, 13 and 7
classes, so 1,638 class tuples; `R = 10`.

**Procedure-defined counts** (built and counted by `costs.py`):
- `Lam(chain)`: the live gates of the lookup circuit (`build_lookup`). For `cg2`, `Lam = 72,094`.
- `Col(chain)`: the XOR gates per bit of one group's columns (`group_columns`). For `cg2`, `Col = 179`.
- The decision netlist inside the lookup circuit (§1.4, stage 3) and therefore `T` itself.

**Parameters.** Integers `N`, `α` and a chain with `2^α − 1 ≥ m`, `2^α ≤ N`, `N mod 2^α ≠ 1`, for which
`chain_ok` holds. Its finite, mechanical conditions are:
- the structural conditions above;
- the rest columns of each component span its space;
- the decision is valid for every class tuple;
- every junction bit takes both values.

Segments, groups and singles are exactly as in 633bc601:
- `A = 2^α`, `U = ⌈N/A⌉`, `r_u = A` except the last segment;
- `G_u = ⌊(r_u − 1)/m⌋`, `e_u = (r_u − 1) mod m`, `G = Σ G_u`, `E = Σ e_u`, `G_max = G_0`.

**Theorem.** For these parameters there is a two-server PIR scheme for databases of `n0 = w·N` bits with perfect
correctness and perfect privacy. Its values are given below; `B_j` and `U_j` are claimed as proven upper bounds,
and all other quantities are exact.

| Quantity | Server 1 | Server 2 |
|---|---|---|
| `S_j` | `w·(U + (K + 1)·G + E)` | same |
| `R_j` | `R·G + E + U` | `R·G + E` |
| `B_j` (bound) | `≤ min(R_1, S_j/w)` | `≤ min(R_2, S_j/w)` |
| `U_j` (bound) | `≤ min(w·R_1, S_j)` | `≤ min(w·R_2, S_j)` |
| `G_A,j` | `w·(R_1 − U) + G_max·Lam` | `w·(R_2 − U) + G_max·Lam` |
| `G_P,j` | `w·Col·G` | same |
| `C_q,j`, `C_a,j` | `A − 1`, `w·U` | same |

`G_Q = 2·(A − 1) + Dec(⌊α/2⌋) + Dec(⌈α/2⌉)` and `G_R = 3·w·U + 2·U + Dec(15) − 3`, the client circuits of a4ad8a8b.

**Scope of the no-padding claim.** It is made for the listed point and checked as described in §5. For other
chains it holds whenever the same checks pass (`lookup_check` exhaustively for the small chains of `costs.py`).

**Listed point.** `N = 10^18/w = 30,517,578,125,000`, `α = 30`, chain `cg2`.
- `U = 28,422` segments. Full segments have `G_u = 31,580,641 = G_max` and `e_u = 29`. The last segment has
  `r = 761,745,096`, `G_u = 22,404,267` and `e_u = 17`.
- `G = 897,575,802,128` and `E = 824,226`.

| | Server 1 | Server 2 |
|---|---:|---:|
| `S_j` | 1,999,999,972,060,430,336 | same |
| `R_j` | 8,975,758,873,928 | 8,975,758,845,506 |
| `G_A,j` | 294,119,942,624,272,862 | 294,119,941,692,940,766 |
| `G_P,j` | 5,264,705,735,259,324,416 | same |
| `C_q,j`, `C_a,j` | 1,073,741,823, 931,332,096 | same |

`G_Q = 2,147,550,118`, `G_R = 2,794,086,365`. Scores:

| W | S | C | L | P |
|---:|---:|---:|---:|---:|
| 588,237,609,405,145,566 | 1,999,999,972,060,430,336 | 2,005,073,919 | 4,941,636,483 | 7,264,705,707,319,754,752 |

`S ≤ 2n` exactly, so the point is feasible for the storage budget `σ = 2`. At that budget, W is 11.8% below
633bc601's 666,669,274,616,180,593, which beats the more-than-10% margin. `checkers/depir_point.py` reproduces the
five numbers from the size-mode output.

## 1. The scheme

### 1.1 Index, 1.3 Query, 1.5 Reconstruction

These are unchanged from a4ad8a8b / 633bc601:
- `β = u·A + s`;
- `q1 = z`, `q2 = z ⊕ e_{s*}`;
- `d[u] = Ans_1[u] ⊕ Ans_2[u]`, then select bit `o` of `d[u*]`.

### 1.2 Stored structure (both servers)

Segment `u`:
- row 0 is `D_u`;
- rows `1..r_u − 1` form `G_u` groups of `m` rows, then `e_u` single rows.

Group `g` stores `K + 1` blocks at offsets `1 + g(K+1) + o`, `o ∈ [0, K]`:
- `o = 0`: a copy of `D_u`;
- `o ≥ 1`: `COL_{u,g,o} = ⊕_{i ∈ h_o} X_{u, gm+1+i} ⊕ [|h_o| even]·D_u`.

Segment `u` occupies `L_u = 1 + (K+1)G_u + e_u` consecutive blocks, with no gaps, so
`S_j = w·(U + (K+1)G + E)`.

**Preprocessing.** Each column is an XOR chain over its rows in increasing order, then `⊕ D` if the weight is even.
`group_columns` builds them and merges identical gates. For `cg2`:
- the rest columns are the code columns of 633bc601 and of the Golay codes;
- the two junctions have weight 2, so each costs one XOR plus `⊕ D`.

Gates are never shared between groups. `G_P,j = w·Col·G`.

### 1.4 Answer (server `j`, query `q`)

For group index `g`, `x_g = (q_{gm+1..gm+m})`. The **lookup circuit** of group index `g` (`build_lookup`) computes
`T(x_g)` as `R` offset vectors of `nb = 7` bits each.

1. **Decoders.** One minterm decoder per component on its `m_i` bits: the split decoder of 633bc601, kept with its
   sub-decoders.
2. **Class wires.** `cls_i[k]` is the XOR (balanced tree) of a disjoint cover of class `k` by decoder terms:
   - full high sub-decoder rows are covered by high-sub-decoder terms (recursively);
   - full low columns by low terms;
   - the remaining values by single minterms.

   The classes partition `GF(2)^{m_i}`, so exactly one class wire is 1.
3. **Decision netlist** (`decision_netlist`).
   - First a netlist is built on fresh one-hot inputs, one per (component, class). It is the "use a junction only
     when needed, last junction first" rule:
     - for 2 components, `j_0 = [count with j_0 = 0 exceeds R]`;
     - for 3 components, `j_1 = [min(a + c_{00}, a' + c_{10}) + d_0 > R]`, then `j_0` from the remaining budget. Here
       `a`, `c`, `d` are the profile entries of the three classes.

     It uses AND gates of class pairs and XOR trees of disjoint terms.
   - It is then **pruned greedily**. For every live gate, from the last to the first, try the replacements
     `{0, 1, a, ¬a, b, ¬b}`. A replacement is kept if the decision stays valid (total ≤ R) on **every** class tuple.
     The check is exact: all 1,638 tuples for `cg2`, as bit-parallel truth tables. Repeat until no replacement is
     accepted.
   - The pruned netlist (509 live gates for `cg2`) is instantiated on the class wires, with constant and repeated
     inputs folded. Its output values define the decision `j(k)`, and hence `T`.
4. **Configuration predicates and indicators.**
   - The reachable configurations of each class are computed exactly over all class tuples.
   - For each rest column `o` of component `i`, the indicator `[o ∈ I(x)]` is formed as follows:
     - group the values `x_i` by the reachable configurations in which `o` is used;
     - XOR the decoder terms of each group;
     - gate each group by a configuration predicate: a junction literal, or a wire of the decision netlist equal to
       the required function of `(j_0, j_1)` on every class tuple, built as one AND/XOR only when no such wire exists;
     - XOR the groups.

     The junction indicator `[J_t ∈ I(x)]` is the wire `j_t` itself.
5. **Two-sided threshold compaction.**
   - In each part, ordered left-to-right for the left part and right-to-left for the right part, the threshold wires
     are `T(u, s) = [at least s indicators among the first u]`, with `T(u+1, s) = T(u, s) ∨ (y_u ∧ T(u, s−1))`.
   - The set of (ones-before, indicator) pairs reachable at each position is computed exactly from the class-level
     reachability. It is used to omit constant terms, to alias equal wires, and to replace `y_u ∧ T(u, s−1)` by `y_u`
     or `T(u, s−1)` when the other factor is implied.
   - Bit `b` of slot `s`'s offset is a XOR of threshold terms of the left part, selecting the position of the
     `s`-th one, and of the right part, selecting the position of the `(R+1−s)`-th one from the right. This is the
     telescoping identity of my parity-table submission. Two consecutive terms whose interval can hold the `s`-th one
     only at one position `p` are replaced by `A(p, s)`, the AND wire of that position.
   - The first threshold of a part whose emptiness is equivalent to "component value 0 with no junction" is the
     negated class wire of 0, when that class is `{0}`.

   These substitutions are identities on every valid execution; the functional test (§6) checks them.

The lookup circuit depends only on `x_g`, so it is built once per group index `g < G_max`; different `g` share no
gate. Group `g` of segment `u` reads slot `s ∈ [R]` at base `b_u + 1 + g(K+1)` plus offset `idx_{g,s}`. Single rows
and server 1's extra `D_u` read are as in 633bc601. `Ans_j[u]` is the XOR chain of the segment's blocks.

**Addresses.** Every execution has `idx ≤ K`, so every address lies in its segment's range. `small_case_test`
checks the range on every small-case execution, and `lookup_check` / `listed_check` check `T(x) ∈ [0, K]^R`.

## 2. Correctness

Every stored form (on group rows and `D`) has odd weight: the `D` copy is `(0, 1)` and the columns are odd-extended.

**Lemma 1 (one group).** For every `x`, the XOR of the `R` blocks read has the form `(x, (R + |x|) mod 2)`.

*Proof.*
- The read set `I(x)` consists of the rest columns of `rest(y_i)` for every `i`, and the junctions `t` with
  `j_t = 1`. On component `i`'s rows, junction `t = i` contributes `cols_i[jr_i]`, junction `t = i − 1` contributes
  `cols_i[jl_i]`, and the rest columns sum to `y_i = x_i ⊕ l·cols_i[jl_i] ⊕ r·cols_i[jr_i]`. So the row part sums to
  `x_i` on every component, and to `x` overall.
- `|I(x)| = Σ_i count_i ≤ R`, by the validity of the decision, which is checked for all class tuples.
- The offsets are distinct, and the remaining `R − |I(x)|` slots read the `D` copy.
- The `D` coefficient is then `(R − |I|) + #{even columns} ≡ R + |x| (mod 2)`, exactly as in 633bc601, Lemma 1. ∎

Lemma 2 (segment) and the correctness theorem then follow word for word as in 633bc601: `D_u` cancels between the
two servers unless `s* = 0` or `s* ≥ r_u`, in which case the XOR is `D_u = X_{u,0}`.

## 3. Privacy

Unchanged: `q1 = z` and `q2 = z ⊕ e_{s*}` are each uniform, so privacy is perfect (`ε_p = 0`) and correctness
never fails (`ε_c = 0`). `small_case_test` checks privacy exhaustively for `A ≤ 8`.

## 4. Exact counts

These are as in 633bc601, with the chain's `K`, `R`, `Lam` and `Col`:
- `S_j = w(U + (K+1)G + E)`;
- `R_2 = RG + E`, `R_1 = R_2 + U`;
- `G_A,j = w(R_j − U) + G_max·Lam`;
- `G_P,j = w·Col·G`;
- `B_j ≤ min(R_j, S_j/w)` and `U_j ≤ min(wR_j, S_j)` are proven upper bounds, satisfying `B ≤ R` and `U ≤ S`
  everywhere;
- `G_Q`, `G_R`, `C_q`, `C_a` are as in a4ad8a8b.

## 5. No padding (§5)

1. **Stored bits.**
   - `D_u` is read by server 1.
   - The group's `D` copy is read when `x_g = 0`, since `T(0)` is all zeros (checked).
   - Every offset `1..K` is read for some `x`. `lookup_check` checks this exhaustively; `listed_check` checks it on
     its samples for `cg2`.
   - A single row is read when `q_s = 1`.
2. **Message bits.** As in 633bc601.
3. **Gates.**
   - **Preprocessing and answer XORs, query and reconstruction.** As in 633bc601.
   - **Lookup circuit.**
     - *Decision netlist.* `decision_check` proves exactly, over all class tuples, that every single-gate
       replacement `{0, 1, a, ¬a, b, ¬b}` of each live netlist gate (3,054 replacements for `cg2`) makes the decision
       invalid for some class tuple. It also proves that no netlist gate is constant or equal (up to negation) to a
       class input or another netlist gate. An invalid decision gives more than `R` columns for some `x`, so the read
       set and the answer change.
     - *Equivalences.* `listed_check` evaluates the built `cg2` circuit on 22,722 inputs. It checks that no live gate
       equals a constant or another existing non-descendant wire, or its negation; a sample can only over-report.
       The inputs are:
       - every class tuple;
       - every component value under every reachable configuration;
       - witnesses for every reachable (ones-before, indicator) pair at every position of both parts;
       - 500 random inputs.
     - *ODC.* `deep_scan` (mode `{"mode": "deep_scan", "part": p}`, 12 parts, outside the timed test) runs the
       single-gate ODC scan of 633bc601 on the same inputs. For each live gate and each replacement, some input must
       change the XOR of the linear forms of the `R` blocks read; offsets above `K` are modelled as the following
       blocks. It found no removable gate in any part. A sample can only over-report.
     - *Small chains.* `lookup_check` performs all of these checks exhaustively over all `2^m` inputs, in both
       layouts (followed by the next group, or by the single rows and the next segment). The chains are `s2a`, `s2b`
       (2 components) and `s3a`, `s3b` (3 components).
   - **Mechanical scans of whole systems.** `small_case_test` runs the single-gate ODC scan and the equivalent-wire
     scan of every circuit of the small systems.
4. **Static duplicate reads.** Within a group, offsets of `I(x)` are distinct. Two slots coincide only when both
   read the `D` copy, which depends on `x` (for an `x` with `R` columns, no slot is empty). `small_case_test` scans
   every pair of read nodes.
5. **Error-only subcircuits.** None.

## 6. Cost script and tests

`costs.py` uses the standard library only and exact integers. `{"mode": "small_case_test", "k": 18}` runs in about
45 s on one core:

- **`small_case_test()`** over 8 systems `(N, α, chain, κ)` with the small chains `s2a`, `s2b`, `s3a`, `s3b`:
  2 and 3 components, `m = 5..7`, `R = 3, 4`, `A = 8, 16`, `κ = 1, 2`, partial segments and single rows. The checks
  are those of 633bc601:
  1. built counts equal the closed forms;
  2. the `B`/`U` bounds;
  3. exhaustive privacy;
  4. correctness on unit databases, with the address range;
  5. the ODC scan of all circuits;
  6. the equivalence and duplicate-read scans.
- **`lookup_check`**: exhaustive, for every small chain in both layouts. It checks:
  - the gate count `Lam`;
  - that the built circuit's offsets equal `T(x)`;
  - Lemma 1;
  - the equivalence scan and the ODC scan;
  - every block read and `T(0) = 0`.
- **`col_check`** for every chain: the column circuit against its specified function.
- **`listed_check`** for `cg2`: `decision_check`, plus the functional test of the built circuit against `T(x)` and
  Lemma 1 on 22,722 inputs, the equivalence scan, and block coverage.

## 7. Relation to published work

- The base scheme is Chor, Goldreich, Kushilevitz and Sudan; covering-code storage is Beimel, Ishai and Malkin.
- The Golay code is the perfect `[23, 12, 7]` binary code (covering radius 3).
- The chain is the parity-check form of an iterated **amalgamated direct sum** of covering codes (Graham and Sloane,
  1985; see Cohen, Honkala, Litsyn and Lobstein, *Covering Codes*, 1997). For normal codes this glues two codes
  along one coordinate, saving one column while keeping the radius at most the sum. Here the radius is computed
  exactly by classes (`chain_R = 10 = 4 + 3 + 3`), and the two saved columns are exactly the margin needed to reach
  `K + 1 = 2m`.
- What is new here:
  1. the chained code and its exact radius computation by classes;
  2. a decision netlist pruned to irredundancy by an exact class-level check;
  3. a two-sided threshold lookup circuit;
  4. exact costs at `n = 10^18`.
