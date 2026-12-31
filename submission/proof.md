# Two-server XOR PIR with covering-code tables and cancelling default reads (W ≈ 0.667·n within S ≤ 2n)

> Written against `rules.md` revision 6.4, sections 2 to 8. The scheme is the square two-server XOR scheme of Chor,
> Goldreich, Kushilevitz and Sudan on 4 KiB blocks, as in my submission a4ad8a8b ("cancelling default reads"),
> with **coded storage** in the spirit of Beimel, Ishai and Malkin (PIR with preprocessing, covering codes).
>
> - **Groups and columns.** The rows of every segment are split into groups of `m = 12` rows. Each group is stored
>   as `K + 1 = 24` blocks: a copy of the segment's default block `D`, and `K = 23` "columns". Each column is the
>   XOR of the rows selected by one column `h_c` of a binary code of redundancy 12 and covering radius 4, plus `D`
>   when `|h_c|` is even.
> - **Reads.** Every query pattern `x` of a group is the sum of at most `R = 4` columns. A server therefore reads at
>   most 4 columns per group, padded to exactly 4 reads with the group's copy of `D`.
> - **Default cancellation.** Every stored column has odd weight in the coordinates (rows, `D`). So the number of
>   `D`'s read has the parity of `R + |x|`, and `D` cancels between the two servers exactly as in a4ad8a8b.
> - **Addresses.** The read offsets come from a lookup circuit on the group's 12 query bits: a minterm decoder and
>   balanced OR trees. It depends only on those bits, so one copy serves all segments.
>
> Every count is an exact closed form in `(N, α, code)`, except two procedure-defined counts that `costs.py`
> builds and counts: `Lam(code)`, the gates of the lookup circuit, and `Col(code)`, the preprocessing gates per bit
> of one group. `costs.py` also builds all circuits on small instances to check counts, correctness, privacy and
> irredundancy. It checks the listed point's lookup circuit exhaustively, at its real size.

Notation. `w = 32768 = 2^15` (one block). ⊕ is XOR; on `w`-bit blocks it is bitwise. `|v|` is the Hamming weight.
`Dec(d)` is the gate count of the full minterm decoder on `d` variables:

    Dec(0) = Dec(1) = 0,      Dec(d) = 2^d + Dec(⌊d/2⌋) + Dec(⌈d/2⌉)   (d ≥ 2),      Dec(15) = 33,236.

## 0. The theorem

**Code.** A code is `(m, R, h_1, …, h_K)` with:
- integers `m ≥ 2`, `R ≥ 1`, `K ≥ m`;
- `h_1..h_K` distinct nonzero vectors of `GF(2)^m`;
- **covering radius ≤ R**: every `x ∈ GF(2)^m` is the sum of at most `R` of them.

The listed point uses the code `c12` of `costs.py`: `m = 12`, `R = 4`, `K = 23`. Its columns, as integers with bit
`i` = row `i` of the group, are

    1, 2, 4, 8, 16, 24, 32, 64, 128, 256, 465, 512, 597, 930, 1024, 1089, 1823, 2048, 2131, 2724, 3430, 3469, 3715.

This is the parity-check matrix of a `[23, 11]` binary code with covering radius 4. I found it by local search and
put it in a basis in which 12 columns are unit vectors. `costs.py` (`table`) verifies the covering radius by
enumerating all sums of at most 4 columns.

**Parameters.** Integers `N`, `α` and a code with `2^α − 1 ≥ m`, `2^α ≤ N` and `N mod 2^α ≠ 1`. These are exactly
the conditions checked by `params_ok` in `costs.py`. Put:

- `A = 2^α`, `U = ⌈N/A⌉`, `r_u = A` rows in segment `u < U − 1` and `r_{U−1} = N − (U − 1)A ∈ [2, A]`;
- `G_u = ⌊(r_u − 1)/m⌋` groups and `e_u = (r_u − 1) mod m` single rows in segment `u`;
- `G = Σ_u G_u`, `E = Σ_u e_u`, `G_max = G_0` (segment 0 is full or the only one, so it has the most groups);
- `T(x)` for `x ∈ GF(2)^m`: the decomposition of `x` into the fewest columns, ties broken by the lexicographically
  least increasing tuple of column indices. It is written as `R` slot indices: the column indices in increasing
  order, padded at the end with `0`.

**Procedure-defined counts** (built and counted by `costs.py`):
- `Lam(code)`: the gates of the lookup circuit of §1.4. For `c12`, `Lam = 29,101`.
- `Col(code)`: the XOR gates per bit of one group's columns (§1.2; equal leading pairs of rows are shared within the
  group). For `c12`, `Col = 47`.

**Theorem.** For these parameters there is a two-server PIR scheme for databases of `n0 = w·N` bits with **perfect
correctness and perfect privacy** whose circuits have the values below. `B_j` and `U_j` are claimed as proven
upper bounds (rules §4.1); all other quantities are exact.

| Quantity | Server 1 | Server 2 |
|---|---|---|
| `S_j` | `w·(U + (K + 1)·G + E)` | same |
| `R_j` | `R·G + E + U` | `R·G + E` |
| `B_j` (proven upper bound) | `≤ min(R_1, S_j/w)` | `≤ min(R_2, S_j/w)` |
| `U_j` (proven upper bound) | `≤ min(w·R_1, S_j)` | `≤ min(w·R_2, S_j)` |
| `G_A,j` | `w·(R_1 − U) + G_max·Lam` | `w·(R_2 − U) + G_max·Lam` |
| `G_P,j` | `w·Col·G` | `w·Col·G` |
| `C_q,j` | `A − 1` | `A − 1` |
| `C_a,j` | `w·U` | `w·U` |

and for the client

    G_Q = 2·(A − 1) + Dec(⌊α/2⌋) + Dec(⌈α/2⌉),      G_R = 3·w·U + 2·U + Dec(15) − 3.

These are the query and reconstruction circuits of a4ad8a8b, unchanged.

**Scope of the no-padding claim.** Correctness, privacy and the cost formulas hold for every code in the range above.
The no-padding property (rules §5, see §5 below) is claimed for the listed point. There, the lookup circuit is
checked exhaustively by `table_check` in both layouts that occur, and every other circuit is irredundant by the
general argument of §5. For other codes it holds whenever `table_check` passes: small codes such as `m = 2` can
have single-literal offset bits, for which the minterm-OR circuit is redundant.

**Listed point.**
- Parameters: `N = 10^18/w = 30,517,578,125,000`, `α = 30`, code `c12`.
- Segments: `U = 28,422`. Full segments have `G_u = 89,478,485 = G_max` groups and `e_u = 3`. The last has
  `r = 761,745,096`, `G_u = 63,478,757` and `e_u = 11`.
- Totals: `G = 2,543,131,500,942`, `E = 85,274`.

| | Server 1 | Server 2 |
|---|---:|---:|
| `S_j` | 1,999,999,996,274,409,472 | same |
| `R_j` | 10,172,526,117,464 | 10,172,526,089,042 |
| `G_A,j` | 333,335,938,799,120,241 | 333,335,937,867,788,145 |
| `G_P,j` | 3,916,666,652,074,770,432 | same |
| `C_q,j`, `C_a,j` | 1,073,741,823, 931,332,096 | same |

`G_Q = 2,147,550,118`, `G_R = 2,794,086,365`. Scores:

| W | S | C | L | P |
|---:|---:|---:|---:|---:|
| 666,669,274,616,180,593 | 1,999,999,996,274,409,472 | 2,005,073,919 | 4,941,636,483 | 5,916,666,648,349,179,904 |

`S ≤ 2n` (exact integers), so the point is feasible for the storage budget `σ = 2`. The protected checker
`checkers/depir_point.py` reproduces these five numbers from the size-mode output.

## 1. The scheme

### 1.1 Index

As in a4ad8a8b: database block `β ∈ [N]` (bits `[βw, (β+1)w)`) is written `β = u·A + s`, with row `s = β mod A` and
segment `u = ⌊β/A⌋`. `X_{u,s}` is that block. Since `w` and `A` are powers of two, the index fields
`o = i mod w`, `s* = ⌊i/w⌋ mod A` and `u* = ⌊i/(wA)⌋` are wiring, and `s* < r_{u*}`.

### 1.2 Stored structure (both servers)

In segment `u`:
- row 0 is the **default block** `D_u = X_{u,0}`;
- rows `1..r_u − 1` form groups `g = 0..G_u − 1`; group `g` has the `m` rows `X_{u, gm+1+i}`, `i ∈ [m]` ("row `i`
  of group `g`");
- the last `e_u` rows, `G_u·m + 1 .. r_u − 1`, are **single rows**.

For column `c ∈ [1, K]`:

    COL_{u,g,c} = ⊕_{i : bit i of h_c = 1} X_{u, gm+1+i}   ⊕   (D_u if |h_c| is even).

Segment `u` occupies `L_u = 1 + (K + 1)·G_u + e_u` consecutive blocks starting at `b_u = Σ_{u'<u} L_{u'}`:

- offset `0`: `D_u`;
- offsets `1 + g(K + 1) + c'` for `c' ∈ [0, K]`: group `g`'s blocks. `c' = 0` is a copy of `D_u`, and `c' = c ≥ 1`
  is `COL_{u,g,c}`;
- offsets `1 + G_u(K + 1) + i'`: the single rows `G_u m + 1 + i'`.

There are no gaps: `S_j = w·Σ_u L_u = w·(U + (K + 1)G + E)`.

**Preprocessing.**
- `D_u`, its copies and the single rows are wiring.
- Column `c` is a chain of XORs over the selected rows, in increasing row order, then `⊕ D_u` if `|h_c|` is even:
  `|h_c| − 1 + [|h_c| even]` gates per bit, with no gate for a unit column. The builder merges identical gates, so
  columns whose chains begin with the same two rows share their first gate.
- Gates are never shared between groups: every gate depends on its group's own rows, and `D_u` enters only as the last
  XOR of a chain.

So `G_P,j = w·Col·G`, where `Col` is counted by building one group (`col_gates`).

### 1.3 Query

As in a4ad8a8b:
- coins `z_1..z_{A−1}`;
- `q1 = z`, `q2 = z ⊕ e` with `e_s = [s = s*]`, so `q2 = q1` when `s* = 0`.

### 1.4 Answer (server `j`, query `q`)

For group index `g` let `x_g = (q_{gm+1}, …, q_{gm+m}) ∈ GF(2)^m` (bit `i` is `q_{gm+1+i}`).

1. **Lookup circuit of group index `g`** (`table_logic`):
   - the full split minterm decoder of the `m` literals (low `⌊m/2⌋`, high `⌈m/2⌉` bits): minterm `v = [x_g = v]`;
   - for each slot `i ∈ [R]` and offset bit `b ∈ [nb]` (`nb = bitlength(K) = 5`), the balanced OR tree (adjacent
     pairs at each level, an odd last item passes up) of the minterms of those `v`, in increasing order, whose slot-`i`
     index `T(v)_i` has bit `b` set. If there is no such `v`, the bit is the constant 0.

   Its outputs are `idx_{g,i} = T(x_g)_i`. It depends only on `x_g`, which is the same in every segment, so it is
   built once per group index `g < G_max` and shared by all segments. Only live gates are counted: `Lam` per group
   index.
2. **Reads of group `g` in every segment `u` with `G_u > g`.** Slot `i ∈ [R]` reads at base `b_u + 1 + g(K + 1)`
   plus offset `idx_{g,i}`. That is `COL_{u,g,c}` if `idx = c ≥ 1`, and the group's copy of `D_u` if `idx = 0`.
3. **Single row `s = G_u m + 1 + i'` of segment `u`**: one read at base `b_u` plus offset
   `q_s·(1 + G_u(K + 1) + i')`, which is row `s` if `q_s = 1` and `D_u` otherwise.
4. **Server 1** also reads `D_u` (offset 0, empty offset vector) once per segment.

`Ans_j[u]` is the bitwise XOR, a chain of XOR gates, of all blocks read for segment `u`. The answer is the `U`
segment answers (`w·U` bits).

**Read addresses.** Every address is a constant base plus an offset vector of wires holding an unsigned binary
number, as rules §4 requires:
- group slots have base `b_u + 1 + g(K + 1)` and offset vector `idx_{g,i}` (`nb` wires, LSB first; constant-0 bits
  are constant wires);
- single rows have base `b_u` and offset `q_s` times a constant (wiring, as in a4ad8a8b).

On every execution of the scheme `idx ≤ K` (since `T(x)_i ∈ [0, K]`), so every address is in
`[b_u, b_u + L_u) ⊆ [0, ⌈S_j/w⌉)`, and adding the base does not wrap. `costs.py` checks the range on every
small-case execution.

### 1.5 Reconstruction

As in a4ad8a8b: `d[u] = Ans_1[u] ⊕ Ans_2[u]`, then bit `o` of `d[u*]` (one-hot selection of `o` in every segment,
then a multiplexer tree over `u*`).

## 2. Correctness

Linear forms. Each stored block is a fixed XOR of database blocks. Write it as a vector over the symbols "rows of
group `g` of segment `u`", "single rows" and `D_u`. A group's block `c'` has the form `(h_{c'}, [|h_{c'}| even])` on
(group rows, `D_u`), and the copy of `D` has the form `(0, 1)`. All these forms have **odd weight**.

**Lemma 1 (one group).** For every `x ∈ GF(2)^m`, the XOR of the `R` blocks read by group `g` of segment `u` has the
form `(x, (R + |x|) mod 2)` on (rows of group `g`, `D_u`).

*Proof.* Let `T(x)` use `p ≤ R` columns `c_1 < … < c_p` with `Σ h_{c_l} = x`, and let `R − p` slots read the copy of
`D`. The row part of the XOR is `Σ h_{c_l} = x`. The `D` part is `(R − p) + #{l : |h_{c_l}| even}`.
Since `|x| ≡ Σ_l |h_{c_l}| ≡ #{l : |h_{c_l}| odd} (mod 2)`, the `D` part is `R − #{odd} ≡ R + |x| (mod 2)`. ∎

**Lemma 2 (segment).** For server `j` and segment `u`, `Ans_j[u] = ⊕_{1 ≤ s < r_u, q_s = 1} X_{u,s} ⊕ τ_j·D_u`,
where `τ_j ≡ R·G_u + e_u + |q_{[1, r_u)}| + [j = 1] (mod 2)`.

*Proof.* By Lemma 1, the groups contribute their selected rows and `D_u` with coefficient
`Σ_g (R + |x_g|) ≡ R·G_u + Σ_g |x_g|`. A single row `s` contributes `X_{u,s}` if `q_s = 1` and `D_u` otherwise. So
the singles contribute their selected rows and `D_u` with coefficient `Σ_s (1 + q_s) ≡ e_u + Σ_s q_s`. Server 1
adds one more `D_u`. ∎

**Theorem (correctness).** For every segment `u`, `Ans_1[u] ⊕ Ans_2[u] = X_{u,s*}` if `s* < r_u`, and `D_u`
otherwise. In particular `d[u*] = X_{u*,s*}`, and the output is bit `o` of it, which is `x_i`.

*Proof.* `q2 = q1 ⊕ e_{s*}`.
- `1 ≤ s* < r_u`: the selected rows differ exactly in `X_{u,s*}`. `|q_{[1,r_u)}|` changes by 1, so `τ_2 ≡ τ_1` and
  `D_u` cancels.
- `s* = 0`, or `s* ≥ r_u` (only in a partial last segment): the selected rows and `|q_{[1,r_u)}|` are equal, so
  `τ_1 ⊕ τ_2 = 1`, and the XOR is `D_u = X_{u,0}`.

Since `s* < r_{u*}`, `d[u*] = X_{u*,s*}`. The reconstruction circuit is that of a4ad8a8b and selects bit `o` of
`d[u*]`. ∎

## 3. Privacy

`q1 = z` is uniform. `q2 = z ⊕ e_{s*}` is uniform for every fixed index. Each server sees a uniform vector
independent of `i`: **perfect privacy** (`ε_p = 0`). Correctness never fails (`ε_c = 0`). `costs.py` checks, for
every index of the small cases with `A ≤ 8`, that `q1 = z` and that `q2` takes each value exactly once over the coins.

## 4. Exact counts

- **Storage** (§1.2): `S_j = w·(U + (K + 1)G + E)`. `G_P,j = w·Col·G`, and `P = S + G_P`.
- **Reads**: per segment, `R` per group, one per single row, and one more for server 1. So `R_2 = R·G + E` and
  `R_1 = R_2 + U`. Every segment has at least one read in each server, because `r_u ≥ 2`.
- **Distinct blocks, used bits (upper bounds).**
  - `B_j ≤ R_j`, since every distinct block is addressed by some read node.
  - `B_j ≤ S_j/w`, since every addressed block lies in the structure.
  - Hence `U_j ≤ w·B_j ≤ min(w·R_j, S_j)`, since each read outputs `w` bits.

  Both are claimed as proven upper bounds, not exact worst cases, and both satisfy the reporting constraints
  `B_j ≤ R_j`, `U_j ≤ S_j` for every parameter in the range: the `min` keeps them within the storage even for a
  degenerate code with more reads than blocks. At the listed point `R_j < S_j/w`, so the bounds are `R_j` and
  `w·R_j`.
- **Answer gates.** Segment `u` XORs its `R_{j,u} ≥ 1` blocks bitwise: `w·(R_{j,u} − 1)` gates, `w·(R_j − U)` in
  total. The lookup circuits add `G_max·Lam`; they are shared by all segments and different group indices share no
  gate, since their inputs are disjoint. There are no other gates: offsets are wiring, and the negated literals of
  the decoder are absorbed into its AND gates.
- **Query and reconstruction**: unchanged from a4ad8a8b. `G_Q = 2(A − 1) + Dec(⌊α/2⌋) + Dec(⌈α/2⌉)`. `G_R` is
  `3wU + 2U + Dec(15) − 3`: the `U·w` answer XORs, the one-hot ANDs and XORs, `Dec(15)` and the `U − 1`
  multiplexers.
- **Communication**: `C_q = A − 1`, `C_a = w·U`.

## 5. No padding (§5)

1. **Stored bits.**
   - `D_u` is read by server 1 on every execution.
   - Each group's copy of `D` is read when `x_g = 0`, since `T(0)` is all zeros.
   - `COL_{u,g,c}` is read when `x_g = h_c`: `T(h_c) = (c, 0, …)`, because a single column is the fewest and the
     columns are distinct.
   - Single row `s` is read when `q_s = 1`.

   Every bit of every block read feeds a XOR gate or an answer output. There are no gaps or headers.
2. **Message bits.** Every query bit changes the read multiset of its group (or single row) for some query, and so
   changes the answer for some database. Every answer bit enters `d` and is selected for some index.
3. **Gates.**
   - **Preprocessing and answer XORs.** Each XOR gate depends on both inputs for some database, and its output
     reaches a read (preprocessing) or an answer output.
   - **Query and reconstruction.** Unchanged from a4ad8a8b.
   - **Lookup circuits** (`table_check`, run at the listed point's real size over all `2^12` inputs `x`).
     - For every live gate and every replacement `{0, 1, a, ¬a, b, ¬b}`, some `x` changes the XOR of the linear forms
       of the `R` blocks read by the group.
     - Offsets above `K` that a replaced circuit may produce address the blocks after the group. Their forms are
       modelled exactly, in the two layouts that occur in a full segment: followed by the next group, and, for the
       last group, followed by the `e = 3` single rows and the next segment. Both pass.
     - Why this suffices. The lookup circuit of group index `g` feeds only that group's reads (in every segment).
       So a changed form of that group's reads for some `x` is a changed form of the segment answer, and some
       database then changes the answer. No gate of the lookup circuit is removable.
     - The same scan passes for every code in `costs.py`.
   - **Equivalent wires** (the full kind-3 test: a gate equal, on every execution, to a constant or to *any* existing
     non-descendant wire, or its negation).
     - Lookup circuit: `table_check` computes the truth table of every live gate over all `2^12` inputs. It checks
       that no gate is constant and that no two live wires (gates or inputs) have equal or complementary tables.
       Every gate is a function of the group's own bits only, so no wire elsewhere can equal it except a constant.
     - Other circuits: they are covered by the general argument above (distinct linear forms of the data for the XOR
       chains; the query and reconstruction of a4ad8a8b).
     - All circuits: `small_case_test` also scans every circuit mechanically for equivalent wires. Flagged pairs are
       re-tested on fresh executions, and none survives.
   - **Mechanical check of every circuit.** `small_case_test` runs a single-gate ODC scan of every circuit
     (preprocessing, query, both answers, reconstruction), comparing all outputs over the small-case executions.
     It finds nothing. A replacement that drives some read address out of range is not a valid circuit, so it
     counts as a change.
   - There are no NOT gates.
4. **Static duplicate reads.** `small_case_test` checks every pair of read nodes of each answer circuit and finds
   none that addresses the same block on every execution. By construction, two read nodes address the same block only
   dynamically:
   - two empty slots of a group (both reading its copy of `D`), which depends on `x_g` (for an `x` with `R` columns
     no slot is empty);
   - a single row with `q_s = 0` and server 1's `D_u` read, which depends on `q_s`.

   Different groups, and different segments, use disjoint blocks.
5. **Error-only subcircuits.** None; both errors are zero.

## 6. Cost script and tests

`costs.py` (standard library, exact integers) evaluates the closed forms of §0 (`closed_form`, `point`). It builds
and counts `Lam` and `Col`. `{"mode": "small_case_test", "k": 18}` runs in about 55 s:

- **`small_case_test()`** over 13 cases `(N, α, code, κ)`, with codes `c3`, `c4`, `c4b`, `c4h`, `c5` (`m = 3..5`,
  `R = 1, 2`). The cases include:
  - several groups per segment, singles, a partial last segment with only single rows, and `κ = 2`;
  - a Hamming code (`c4h`) whose offsets use every address value;
  - even-weight columns (the `⊕ D` branch).

  For each case it checks:
  1. built gate counts equal the closed forms for preprocessing, query, both answers and reconstruction, together
     with the message lengths and read counts;
  2. simulated worst-case `B_j`, `U_j` (every query) are at most the claimed bounds;
  3. exhaustive privacy for `A ≤ 8`;
  4. correctness on every index, for the zero, unit and random databases (XOR-linearity in the data makes the unit
     databases a proof for every database), with every read address in range;
  5. the single-gate ODC scan of all circuits. Its coins include every pattern of a group's `m` bits, repeated in
     all groups.
  6. the equivalent-wire scan of every circuit (no live gate equals a constant or another existing non-descendant
     wire or its negation) and the static-duplicate-read scan of both answer circuits. Candidates are re-tested on 30
     fresh databases and more coins.

  The small codes were chosen among codes whose lookup circuit is irredundant. The `m = 2` codes I tried are
  redundant, because their offset bits are single literals.
- **`table_check()`**, exhaustive over `GF(2)^m`, for every code and for the listed point in both layouts. It checks:
  - the gate count `Lam`;
  - the **function of the built lookup circuit**: for every `x`, its decoded ordered offset tuple equals `T(x)`, the
    function §0 prescribes;
  - that the decoded offsets are in `[0, K]` and that their forms XOR to `(x, R + |x|)`, i.e. Lemma 1 for the built
    circuit;
  - the ODC criterion of §5.3;
  - that no live gate is equivalent to a constant or to another wire (equal or complementary truth tables).
- **`col_check()`**, for every code, functionally tests the procedure-defined column circuit (`group_columns`,
  counted as `Col`). It is built on fresh one-bit inputs (the `m` rows and `D`) and evaluated on all `2^(m+1)`
  inputs, 8,192 for `c12`. Every column output must equal its specified function
  `⊕_{i ∈ h_c} row_i ⊕ [|h_c| even]·D`.

## 7. Relation to published work

- **Base scheme.** The square two-server scheme is that of Chor, Goldreich, Kushilevitz and Sudan (FOCS 1995 /
  JACM 1998).
- **Coded storage.** Storing XORs of subsets of rows, so that every query pattern costs few reads, is the
  covering-code idea of Beimel, Ishai and Malkin, *Reducing the servers' computation in private information
  retrieval: PIR with preprocessing* (CRYPTO 2000 / J. Cryptology 2004).
- **What is new here:**
  1. **Odd extension.** Even-weight columns get `D` added, so that with padding by the group's copy of `D` the
     default coefficient is always `R + |x|`. The cancelling default reads of a4ad8a8b then work unchanged.
  2. **Layout.** A per-group copy of `D` at offset 0 makes every group's address a plain constant base plus the
     lookup output. No frame alignment and no slot-enable logic are needed.
  3. **The code itself.** A concrete `[23, 11]` code with covering radius 4, giving storage factor
     `(K + 1)/m = 2` and read factor `R/m = 1/3`.
  4. **Exact costs and an exhaustive irredundancy check** of the lookup circuit at full size.
- **Comparison.**
  - Against my parity-table scheme (S ≈ W ≈ 1.001n; a `k`-row parity group is the special case `K = k + 1`,
    `R = (k + 1)/2`), this point trades storage for server work: `W ≈ 0.667n` at `S ≈ 2n`.
  - Against a4ad8a8b (`W ≈ 2n`, `S = n`), it trades one extra `n` of storage for a 3× smaller `W`.
