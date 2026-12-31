# Two-server XOR PIR with cancelling default reads (S = n, no preprocessing)

> Written against `rules.md` revision 6.4, sections 2 to 8. The scheme is the square two-server scheme of Chor,
> Goldreich, Kushilevitz and Sudan, laid out on 4 KiB blocks, with one change that removes every selection gate of
> the servers: an unselected row is not masked by an AND but **re-read at a default row**, and pairs of default
> reads cancel in the XOR. A parity asymmetry between the two servers makes the cancellation exact. Both servers store
> the database verbatim. Every cost below is an exact closed form; `costs.py` evaluates it and builds the circuits
> on small instances to check the counts, correctness, privacy and irredundancy.

Notation. `w = 32768 = 2^15` (one block). `[k] = {0, …, k−1}`. ⊕ is XOR; on `w`-bit blocks it is bitwise.
`Dec(d)` is the gate count of the full minterm decoder on `d` variables:

    Dec(0) = Dec(1) = 0,      Dec(d) = 2^d + Dec(⌊d/2⌋) + Dec(⌈d/2⌉)   (d ≥ 2).

(Values: `Dec(2) = 4`, `Dec(3) = 12`, `Dec(4) = 24`, `Dec(7) = 164`, `Dec(8) = 304`, `Dec(15) = 33,236`.)

## 0. The theorem

**Theorem.** Let `N` and `α` be integers with `N ≥ 4`, `α ≥ 2` and `2^α ≤ N`. Put `A = 2^α`,
`U = ⌈N/A⌉` and `ρ = N − (U−1)·A` (so `1 ≤ ρ ≤ A`), and assume `ρ ≥ 2`. There is a two-server PIR scheme for
databases of `n0 = w·N` bits with **perfect correctness and perfect privacy** whose circuits have exactly:

| Quantity | Server 1 | Server 2 |
|---|---|---|
| `S_j` (bits stored) | `w·N` | `w·N` |
| `R_j` (read nodes) | `N` | `N − U` |
| `B_j` (distinct blocks, worst case) | `N` | `N − U` |
| `U_j` (distinct used stored bits, worst case) | `w·N` | `w·(N − U)` |
| `G_A,j` (answer gates) | `w·(N − U)` | `w·(N − 2U)` |
| `G_P,j` (preprocessing gates) | `0` | `0` |
| `C_q,j` (query bits) | `A − 1` | `A − 1` |
| `C_a,j` (answer bits) | `w·U` | `w·U` |

and, for the client,

    G_Q = 2·(A − 1) + Dec(⌊α/2⌋) + Dec(⌈α/2⌉),
    G_R = 3·w·U + 2·U + Dec(15) − 3.

Hence the scored costs are

    W = 2·w·N − w·U,   S = w·N,   C = A − 1 + w·U,   L = G_Q + G_R,   P = w·N,

with `ε_c = ε_p = 0` (declared `"perfect"`).

**Listed point** (`costs.py`, `PARAMS`): `N = 10^18 / w = 30,517,578,125,000`, `α = 30`, so `n0 = 10^18` exactly,
`A = 1,073,741,824`, `U = 28,422`, `ρ = 761,745,096 ≥ 2`. It is used at `n = 10^18` with the padding conversion
(§5.1) at `n0 = n`, i.e. as is:

| | Server 1 | Server 2 |
|---|---:|---:|
| `S` | 1,000,000,000,000,000,000 | 1,000,000,000,000,000,000 |
| `R = B` | 30,517,578,125,000 | 30,517,578,096,578 |
| `U` | 1,000,000,000,000,000,000 | 999,999,999,068,667,904 |
| `G_A` | 999,999,999,068,667,904 | 999,999,998,137,335,808 |
| `G_P` | 0 | 0 |
| `C_q`, `C_a` | 1,073,741,823, 931,332,096 | 1,073,741,823, 931,332,096 |

`G_Q = 2,147,483,646 + 2·33,236 = 2,147,550,118`, `G_R = 2,793,996,288 + 56,844 + 33,236 − 3 = 2,794,086,365`.

    W = 1,999,999,999,068,667,904   S = 10^18   C = 2,005,073,919   L = 4,941,636,483   P = 10^18.

`S = n` lies in `[⌈n/2⌉, 1000·n]` (§4.3); every number is below `10^60`.

## 1. The scheme

**Index and layout.** The database is `x ∈ {0,1}^{n0}`, `n0 = w·N`, and **both servers store it verbatim**:
`DS_1 = DS_2 = x`, bit `p` of the structure is `x_p`. Block `β ∈ [N]` is therefore bits `[β·w, (β+1)·w)` of `x`;
call it `X_β`. Write every block number as `β = u·A + s` with `s = β mod A` (the *row*) and `u = ⌊β/A⌋ ∈ [U]` (the
*segment*). Segment `u` contains the rows `s < r_u`, where `r_u = A` for `u < U−1` and `r_{U−1} = ρ`; we write
`X_{u,s} = X_{u·A+s}`. Every segment contains rows `0` and `1` (`r_u ≥ 2`).

The index `i ∈ [n0]` arrives as `ℓ = ⌈log₂ n0⌉` wires. Because `w` and `A` are powers of two, its fields are wiring:
`o = i mod w` (wires `i_0..i_14`), `s* = ⌊i/w⌋ mod A` (wires `i_15..i_{14+α}`) and `u* = ⌊i/(wA)⌋` (wires
`i_{15+α}..i_{ℓ−1}`; there are `⌈log₂ U⌉ = ℓ − 15 − α` of them, since `U − 1 = ⌊(N−1)/A⌋`). Then
`x_i = bit o of X_{u*,s*}`, `s* ∈ [A]`, `u* ∈ [U]` and `s* < r_{u*}` (because `u*·A + s* = ⌊i/w⌋ < N`).

**Query.** The client draws `A − 1` coins `z_1, …, z_{A−1}` and sends

    q1 = (z_1, …, z_{A−1}),        q2 = (z_1 ⊕ e_1, …, z_{A−1} ⊕ e_{A−1}),   e_s = [s* = s].

(For `s* = 0`, `q2 = q1`.) The client keeps `o` and `u*` (wiring).

**Answer.** For each segment `u` and each *slot* `s ∈ [1, r_u)`, both servers have one read node at address

    u·A + q_s·s

(the query bit `q_s` of the server's own query decides: row `s` if `q_s = 1`, the *default row* `0` if `q_s = 0`).
Server 1 has, in addition, slot `0` in every segment: a read node at the constant address `u·A`. Server `j`'s answer
for segment `u` is the bitwise XOR of the blocks read by its slots of that segment:

    Ans_1[u] = X_{u,0} ⊕ ⊕_{s=1..r_u−1} X_{u, q1_s·s},      Ans_2[u] = ⊕_{s=1..r_u−1} X_{u, q2_s·s}.

The answer is the `U` segment answers, `w·U` bits.

**Reconstruction.** The client forms `d[u] = Ans_1[u] ⊕ Ans_2[u]` for all `u`, takes bit `o` of every `d[u]` with a
one-hot selection, and selects segment `u*` with a multiplexer tree: `out = bit o of d[u*]`.

## 2. Correctness

Fix `x`, `i` (so `o`, `s*`, `u*`) and `z`. Write `Z_j(u) = #{s ∈ [1, r_u) : q_{j,s} = 0}`. Grouping the slots of
segment `u` by the block they read,

    Ans_1[u] = ⊕_{s ∈ [1,r_u), q1_s = 1} X_{u,s}  ⊕  (1 + Z_1(u))·X_{u,0},
    Ans_2[u] = ⊕_{s ∈ [1,r_u), q2_s = 1} X_{u,s}  ⊕  Z_2(u)·X_{u,0},

where `k·X` means `X` if `k` is odd and `0` if `k` is even (a block XORed with itself vanishes). Take `u = u*`
(`s* < r_{u*}`):

- **`s* ≥ 1`.** `q2` differs from `q1` exactly at position `s*`, which is a slot of segment `u*`. The first sums
  differ exactly by the term `X_{u*,s*}`; and `Z_2(u*) = Z_1(u*) ± 1`, so `1 + Z_1(u*) ≡ Z_2(u*) (mod 2)` and the
  default-row terms are equal. Hence `d[u*] = X_{u*,s*}`.
- **`s* = 0`.** `q2 = q1`, so the first sums are equal and `Z_2(u*) = Z_1(u*)`; the default-row coefficients are
  `1 + Z` and `Z`, of different parity. Hence `d[u*] = X_{u*,0}`.

In both cases `d[u*] = X_{u*,s*}`, and `out = bit o of d[u*] = x_{(u*·A + s*)·w + o} = x_i`, for every database,
index and coin string: **correctness is perfect** (`ε_c = 0`). (Only segment `u*` matters; the other segments'
`d[u]` are arbitrary and are discarded by the selection.) The reconstruction circuit of §4.4 computes exactly this
selection: `y_u = ⊕_o (e'_o ∧ d[u]_o) = d[u]_o` with the one-hot `e'` of `o`, and the tree outputs `y_{u*}`.

## 3. Privacy

Servers have no coins and their structures do not depend on the index, so a server's view is a function of its
query (§7). `q1 = z` is uniform on `{0,1}^{A−1}` whatever the index. `q2 = z ⊕ e` with `e = (e_1, …, e_{A−1})` a
vector fixed by the index (the zero vector for `s* = 0`); for every fixed `e`, `z ↦ z ⊕ e` is a bijection of
`{0,1}^{A−1}`, so `q2` is uniform as well. Both servers' views have the same distribution for every two indices:
**privacy is perfect** (`ε_p = 0`). (`costs.py` checks for every index of the small cases that `q2` takes every
value exactly once over the coins.)

## 4. Circuits and exact counts

A gate is any function of at most two bits (cost 1); wires, fan-out and constants are free. Negations are never
separate gates: every literal `¬v` is absorbed into the truth table of the 2-input gate that consumes it (e.g.
`¬a ∧ ¬b` is one gate). No circuit below contains a NOT gate, a gate with a constant input, or a gate with two equal
inputs, and no two gates have the same table and inputs, so every gate listed is counted exactly once.

### 4.1 Preprocessing: `G_P,j = 0`, `S_j = w·N`

The structure is `x` itself, written once: `S_j = n0 = w·N` bits and `P_j = S_j + 0`. Every stored bit is read on
every execution by server 1, and by server 2 whenever its block is addressed (see `U_2` below), and every bit of every
block read feeds an XOR gate or an answer output, so no stored bit is unused (§5 kind 1).

### 4.2 Answer: `R_j`, `B_j`, `U_j`, `G_A,j`

**Read addresses.** The address of slot `s ≥ 1` in segment `u` is the constant base `u·A` plus the offset `q_s·s`.
The offset is a vector of `α` wires carrying an unsigned binary number: wire `k` is `q_s` if bit `k` of `s` is `1`,
and the constant `0` otherwise. Its value is `q_s·s ∈ {0, s}`; it is pure wiring (fan-out of `q_s` and constants),
no gate. Slot `0` of server 1 has the empty offset and base `u·A`. Every address is `u·A + s'` with
`s' ∈ {0, s}`, `s < r_u`, hence lies in `[0, N) = [0, ⌈S_j/w⌉)` on every execution; adding the base does not wrap.

**Read nodes.** Server 1 has `Σ_u r_u = N` read nodes (slots `0..r_u−1` in each segment). Server 2 has
`Σ_u (r_u − 1) = N − U`.

**Distinct blocks.** `B_j ≤ R_j` always. For the all-ones query every slot `s` of segment `u` reads row `s`, so all
read nodes address different blocks: the worst case is attained, `B_1 = N` and `B_2 = N − U`.

**Used bits.** Every bit of every block read feeds a gate or an output, so `U_j = w ·` (number of distinct blocks
read), whose maximum is `w·B_j`: `U_1 = w·N`, `U_2 = w·(N − U)`. (For server 2, each segment has `r_u − 1` read
nodes, so it never touches more than `r_u − 1` distinct rows of a segment.)

**Gates.** Segment `u` XORs its slots' blocks bitwise: server 1 has `r_u` blocks, `w·(r_u − 1)` XOR gates; server 2
has `r_u − 1` blocks, `w·(r_u − 2)` XOR gates (zero when `r_u = 2`: then its single read is output directly).
Summing over segments, `G_A,1 = w·(N − U)` and `G_A,2 = w·(N − 2U)`. These are the only gates (the read offsets are
wiring). With `C_a,j = w·U` (one block per segment) and `C_q,j = A − 1`.

So `W_1 = w·N + w·(N − U)` and `W_2 = w·(N − U) + w·(N − 2U) < W_1`, giving `W = 2wN − wU`.

### 4.3 Query: `G_Q = 2(A − 1) + Dec(⌊α/2⌋) + Dec(⌈α/2⌉)`

The circuit takes the `α` wires of `s*` and the coins. `q1` is the coin wires themselves (no gate).

- **Minterm decoders.** Split the `α` wires into the low `h = ⌊α/2⌋` and the high `α − h`. For a set of `d` wires,
  the full decoder outputs every minterm `[wires = v]`, `v ∈ [2^d]`: for `d = 0` the constant `1`; for `d = 1` the
  two literals `¬b_0`, `b_0` (no gate); for `d ≥ 2`, recursively, split into `⌊d/2⌋` low and `⌈d/2⌉` high wires and
  take one AND per `v` of the high minterm `v ≫ ⌊d/2⌋` and the low minterm `v mod 2^{⌊d/2⌋}` (literal polarities
  absorbed): `Dec(d)` gates. Both sub-decoders of `s*` are full: `Dec(h) + Dec(α − h)` gates.
- **Top level.** For `s = 1, …, A − 1`: `e_s = AND(H_{s ≫ h}, L_{s mod 2^h})` (one gate) and
  `q2_s = z_s ⊕ e_s` (one gate). The minterm `e_0` is not built. That is `2(A − 1)` gates.

Every sub-decoder minterm is used: low minterm `v` by `s = v + 2^h` (or `s = v` when `v ≠ 0`), high minterm `v` by
`s = v·2^h + 1`. Hence `G_Q = 2(A − 1) + Dec(⌊α/2⌋) + Dec(⌈α/2⌉)`. At `α = 30`: `2·(2^30 − 1) + 2·Dec(15)`.

### 4.4 Reconstruction: `G_R = 3wU + 2U + Dec(15) − 3`

Inputs: `Ans_1`, `Ans_2` (`w·U` bits each), the 15 wires of `o` and the `⌈log₂ U⌉` wires of `u*`.

- `d[u]_b = Ans_1[u]_b ⊕ Ans_2[u]_b` for every `u ∈ [U]`, `b ∈ [w]`: `w·U` gates.
- Full minterm decoder of `o` (15 wires): `Dec(15)` gates, outputs `e'_b = [o = b]`.
- For each segment `u`: `y_u = ⊕_{b ∈ [w]} (e'_b ∧ d[u]_b)`, i.e. `w` ANDs and `w − 1` XORs: `U·(2w − 1)` gates.
- Multiplexer tree over `y_0, …, y_{U−1}` indexed by the wires of `u*` (the reference construction of
  `build_mux_tree`: adjacent pairs at each level, an odd last item passes up; each multiplexer
  `a ⊕ (t ∧ (a ⊕ b))` is 3 gates): `3(U − 1)` gates.

Total `wU + Dec(15) + U(2w − 1) + 3(U − 1) = 3wU + 2U + Dec(15) − 3`. (For `U = 1` the tree is empty and `u*` has no
wires.)

## 5. No padding (§5)

1. **Stored bits.** Each stored bit is read and fed to a gate or an output on some execution (server 1: every
   execution; server 2: e.g. the all-ones query reads every row `s ≥ 1`, and a query with some `q_s = 0` reads row 0).
   There are no headers, gaps or copies; `n0 = wN` so no block is partial.
2. **Message bits.** Every `q_s` (`s ∈ [1, A−1]`) drives the address of slot `s` in segment 0 (which has it:
   indeed `r_0 = A`: for `U ≥ 2` segment 0 is full, and `U = 1` forces `N = A`), so it changes the answer for some
   database; `q_0` does not
   exist. Every answer bit enters the reconstruction through `d`, and is selected on some index. No message bit
   equals another bit of the same message on every execution (the query bits are independent uniform bits; the
   answer bits are XORs of different blocks).
3. **Gates.** No gate can be replaced by a constant or by one of its inputs (possibly negated) without changing an
   output on some execution: XORs of blocks depend on both arguments for some database; decoder ANDs and the
   `e'_b ∧ d[u]_b` ANDs differ from each argument for some index/answer; `q2_s = z_s ⊕ e_s` is an output; the
   multiplexers select between two reachable sub-ranges of `u*`. There are no NOT gates to absorb.
   `costs.py` tests this mechanically (§6) for every gate of all four circuits, comparing **all** outputs (both
   queries, both answers and the output bit); the challenge's own `checkers/odc_scan.py` also reports `0` removable
   gates on the query circuits for `α = 2, 3, 4` and on the reconstruction circuits of `(N, α, κ) = (6,2,1),
   (10,2,1), (6,2,2), (18,2,1)` (run locally before submission).
4. **Static duplicate reads.** Two read nodes of the same segment address the same block only when both select the
   default row (`q_s = q_{s'} = 0`, or slot 0 and a slot with `q_s = 0`), which is not every execution; nodes of
   different segments always address different blocks.
5. **Error-only subcircuits.** None; both errors are zero.

## 6. Cost script and small-case test

`costs.py` (standard library, exact integers) evaluates exactly the closed forms of §0 (`closed_form`, `point`)
and lists one native point, `PARAMS = [(30,517,578,125,000, 30)]`. Its stdin/stdout entrypoint prints the point in
the `depir_point` checker format (`{"mode": "size", "k": 18}`) and runs `small_case_test()`
(`{"mode": "small_case_test", "k": 18}`). No count is procedure-defined: every count is a closed form. As an
independent check, `costs.py` builds the four circuits for a generic block width `ω = 2^κ` (the theorem is the case
`κ = 15`) and, on the 11 cases `(N, α, κ)` ∈ {(4,2,1), (6,2,1), (7,2,1), (6,2,2), (10,2,2), (11,3,2), (6,2,3),
(6,2,4), (18,2,1), (18,4,1), (35,5,1)}, asserts:

- the gate counts of the built query, answer and reconstruction circuits equal `G_Q`, `G_A,1`, `G_A,2`, `G_R`
  (with `ω` in place of `w`, `κ` in place of 15);
- the read-node counts equal `R_j`, and the worst-case distinct blocks and used bits equal `B_j`, `U_j` (every query
  enumerated for `A ≤ 16`; otherwise the all-ones query, which attains `B_j ≤ R_j`);
- correctness on every index and coin string (all coins for `A ≤ 4`, 16 random coin strings otherwise), for every
  database in the two cases `(4,2,1)`, `(6,2,1)`, and otherwise for the zero, all-ones, all unit and 24 random
  databases;
- privacy: for every index (cases with `A ≤ 8`), `q1 = z` and `q2` takes each of the `2^{A−1}` values exactly once;
- the single-gate ODC scan of §5.3 finds nothing, over executions that include all indices, the zero, all-ones and
  every unit database and random coins. (A replacement counts as harmless only if it changes no output on any tested
  execution; testing fewer executions can only over-report, never hide, a removable gate.)

The cases cover segment counts `U = 1, 2, 3, 5`, a partial last segment (`ρ < A`) and a full one, decoders with
`α = 2..5` and `κ = 1..4` (so every branch `d = 0, 1, ≥ 2` of the decoder recursion and both even and odd splits),
and odd-sized multiplexer trees. The test runs in about 15 s.

## 7. Relation to published work

- **Source.** The structure is the classical two-server "square" scheme of Chor, Goldreich, Kushilevitz and Sudan
  (FOCS 1995 / JACM 1998): the database as a matrix, the client sends a random subset of rows to one server and the
  same subset with the wanted row flipped to the other, each server returns the XOR of the selected rows, and the
  client XORs the answers. Here rows are sets of 4 KiB blocks (`A` rows per segment, `U` segments).
- **What is new here.** (i) The row selection is done by the **read address** instead of by gates: an unselected
  slot reads the default row 0, and default reads cancel in pairs. This removes all `w·N` AND gates of the usual
  server and gives `W ≈ 2n` instead of `≈ 3n` at the information-theoretic storage `S = n` with `P = n`. (ii) The
  parity asymmetry (server 1 has one extra constant slot per segment) that makes the cancellation exact for both
  servers, including the wanted row 0. (iii) The explicit circuits and exact gate counts, and the parameters
  (`α = 30`, balancing `C_q = 2^30 − 1` against `C_a = wU`).
- **Lower-bound context.** Without extra storage, two-server information-theoretic PIR requires the servers to touch
  essentially the whole database (Beimel, Ishai and Malkin, CRYPTO 2000), so `w·R_1 = n` is unavoidable at `S = n`.
