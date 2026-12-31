# Two-server XOR PIR with parity tables and cancelling default reads (S ≈ W ≈ (1 + 1/k)·n)

> Written against `rules.md` revision 6.4, sections 2 to 8. The scheme is the square two-server scheme of Chor,
> Goldreich, Kushilevitz and Sudan on 4 KiB blocks, as in my submission a4ad8a8b ("cancelling default reads"), with
> one change on the server side. The rows of every segment are grouped into groups of `k = 2^a − 1` rows, and each
> group is stored with **one extra block, the XOR `P` of its rows**. For a group whose query bits select more than
> half of its rows, the server reads `P` and the rows **not** selected. Either way it reads at most
> `t = (k + 1)/2` blocks per group, padded to exactly `t` by reads of a default block `D`. Because `k` is odd, the
> number of default reads has a fixed parity relation to the query, so `D` cancels between the two servers exactly as
> in the default-read scheme. A small address circuit per group (majority, complement, two-sided compaction) computes
> the read offsets; it depends only on that group's query bits, so one copy serves all segments.
>
> Every count is an exact closed form, except one procedure-defined count, `Idx(a)` (§4.2.3), which `costs.py`
> builds and counts. `costs.py` also builds all circuits on small instances to check counts, correctness, privacy
> and irredundancy.

Notation. `w = 32768 = 2^15` (one block). ⊕ is XOR; on `w`-bit blocks it is bitwise. `|v|` is the Hamming weight.
`Dec(d)` is the gate count of the full minterm decoder on `d` variables:

    Dec(0) = Dec(1) = 0,      Dec(d) = 2^d + Dec(⌊d/2⌋) + Dec(⌈d/2⌉)   (d ≥ 2),      Dec(15) = 33,236.

## 0. The theorem

**Parameters.** Integers `N`, `α`, `a` with `a ≥ 2`, `α ≥ a`, `a | α`, `2^α ≤ N` and `N mod 2^α ≠ 1` (every segment
has at least two rows). These are exactly the conditions checked by `params_ok` in `costs.py`. Put:

- `A = 2^α`, `U = ⌈N/A⌉`, `ρ = N − (U − 1)·A ∈ [1, A]`; segment `u` has `r_u` rows (`r_u = A` for `u < U − 1`,
  `r_{U−1} = ρ`);
- `k = 2^a − 1`, `h = 2^{a−1} − 1 = (k − 1)/2`, `t = h + 1 = 2^{a−1}`;
- `G_u = ⌊(r_u − 1)/k⌋` groups and `e_u = (r_u − 1) mod k` single rows in segment `u`;
- `G = Σ_u G_u`, `E = Σ_u e_u`, `G_max = (A − 1)/k`.

Since `a | α`, `2^a − 1` divides `2^α − 1`, so a full segment has exactly `G_max` groups and no single row. Segment 0
is full: for `U ≥ 2`, and for `U = 1` because then `N = A`.

**Address-logic counts.**

    Pop(1) = 0,  Pop(a) = 2·Pop(a−1) + 5(a−1);      Maj(a) = 2·Pop(a−1) + 4(a−1);
    Th(a)  = Σ_{j=2..h}(h−j+2) + Σ_{j=1..h}(h−j+1) + Σ_{j=1..h−1}(h−j+1)      (left thermometer)
           + Σ_{j=2..h}(h−j+1) + Σ_{j=1..h}(h−j)   + Σ_{j=1..h−1}(h−j)        (right thermometer)
           + h                                                                (slot enables);
    Th0(a) = Th(a) − 3h + 1;
    Idx(a) = the number of XOR gates of the index chains of §4.2.3 (procedure-defined; costs.py builds and counts it).
    Λ1 = Maj(a) + k + Th(a) + Idx(a),     Λ0 = Maj(a) + k + Th0(a) + Idx(a),     Λ = Λ0 + (G_max − 1)·Λ1.

Values (computed by `costs.py`):

| a | Maj | Th | Th0 | Idx |
|---|---:|---:|---:|---:|
| 2 | 4 | 2 | 0 | 2 |
| 3 | 18 | 28 | 20 | 16 |
| 4 | 52 | 152 | 132 | 102 |
| 5 | 126 | 688 | 644 | 563 |
| 6 | 280 | 2,912 | 2,820 | 2,848 |
| 7 | 594 | 11,968 | 11,780 | 13,665 |
| 10 | 5,056 | 783,872 | 782,340 | 1,285,044 |

**Theorem.** For these parameters there is a two-server PIR scheme for databases of `n0 = w·N` bits with
**perfect correctness and perfect privacy** whose circuits have exactly the values below (`B_j` and `U_j` are claimed as proven upper bounds, as
rules §4.1 allows; all other quantities are exact):

| Quantity | Server 1 | Server 2 |
|---|---|---|
| `S_j` | `w·(N + G)` | `w·(N + G)` |
| `R_j` | `t·G + E + U` | `t·G + E` |
| `B_j` (proven upper bound) | `≤ R_1` | `≤ R_2` |
| `U_j` (proven upper bound) | `≤ w·R_1` | `≤ w·R_2` |
| `G_A,j` | `w·(R_1 − U) + Λ` | `w·(R_2 − U) + Λ` |
| `G_P,j` | `w·(k − 1)·G` | `w·(k − 1)·G` |
| `C_q,j` | `A − 1` | `A − 1` |
| `C_a,j` | `w·U` | `w·U` |

and for the client

    G_Q = 2·(A − 1) + Dec(⌊α/2⌋) + Dec(⌈α/2⌉),      G_R = 3·w·U + 2·U + Dec(15) − 3,

which are the query and reconstruction circuits of a4ad8a8b, unchanged. Hence

    W = 2·w·R_1 − w·U + Λ,   S = w·(N + G),   C = A − 1 + w·U,   L = G_Q + G_R,   P = w·(N + G) + w·(k − 1)·G.

**Listed point** (`PARAMS`): `N = 10^18 / w = 30,517,578,125,000`, `α = 30`, `a = 10`.

- Derived values: `k = 1023`, `h = 511`, `t = 512`, `A = 2^30`, `U = 28,422`, `ρ = 761,745,096`.
- Groups: `G_max = 1,049,601` in each of the 28,421 full segments. The last segment has `G_{U−1} = 744,618` and
  `e_{U−1} = 881`. In total `G = 29,831,454,639` and `E = 881`.
- Address logic: `Λ1 = 2,074,995`, `Λ0 = 2,073,463`, `Λ = 2,177,916,825,463`.
- It is used at `n = 10^18` as is (padding conversion at `n0 = n`).

| | Server 1 | Server 2 |
|---|---:|---:|
| `S` | 1,000,977,517,105,610,752 | 1,000,977,517,105,610,752 |
| `R = B` | 15,273,704,804,471 | 15,273,704,776,049 |
| `U` | 500,488,759,032,905,728 | 500,488,758,101,573,632 |
| `G_A` | 500,490,936,018,399,095 | 500,490,935,087,066,999 |
| `G_P` | 999,022,481,934,188,544 | 999,022,481,934,188,544 |
| `C_q`, `C_a` | 1,073,741,823, 931,332,096 | 1,073,741,823, 931,332,096 |

`G_Q = 2,147,550,118`, `G_R = 2,794,086,365`, and

    W = 1,000,979,695,051,304,823   S = 1,000,977,517,105,610,752   C = 2,005,073,919
    L = 4,941,636,483               P = 1,999,999,999,039,799,296.

`S ≈ 1.000978·n` lies in `[⌈n/2⌉, 1000n]` and in the storage budget `σ = 1.1` (`10·S ≤ 11·n`). Every number is
below `10^60`.

## 1. The scheme

**Index.** As in a4ad8a8b: block `β ∈ [N]` (bits `[βw, (β+1)w)` of `x`) is written `β = u·A + s` with row
`s = β mod A` and segment `u = ⌊β/A⌋`, and `X_{u,s}` is that block. Since `w` and `A` are powers of two, the index
fields `o = i mod w`, `s* = ⌊i/w⌋ mod A` and `u* = ⌊i/(wA)⌋` are wiring, and `s* < r_{u*}`.

**Groups.** In segment `u`, row 0 is the **default block** `D_u = X_{u,0}`. Rows `1..r_u − 1` form groups
`g = 0..G_u − 1`; group `g` has the `k` rows `X_{u, gk+1+i}`, `i ∈ [k]` ("position `i` of group `g`"). The last
`e_u` rows, `G_u·k + 1 .. r_u − 1`, are **single rows**. The parity of group `g` is
`P_{u,g} = ⊕_{i∈[k]} X_{u,gk+1+i}`.

**Stored structure (both servers).** Segment `u` occupies `L_u = G_u·2^a + 1 + e_u = r_u + G_u` consecutive blocks
starting at `b_u = Σ_{u'<u} L_{u'}`, arranged in frames of `2^a` blocks. In frame `f` (offsets `f·2^a .. f·2^a + k`):

- position 0 holds `D_u` for `f = 0`, and `P_{u,f−1}` for `f ≥ 1`;
- positions `1..k` hold the rows of group `f` (position `p` holds group position `p − 1`) when `f < G_u`;
- the last frame `f = G_u` holds `P_{u,G_u−1}` (if `G_u ≥ 1`) at position 0 and the single rows at positions
  `1..e_u`.

So row `gk + 1 + i` is at offset `g·2^a + i + 1`, the parity `P_{u,g}` at offset `(g+1)·2^a`, `D_u` at offset 0, and
single row `G_u·k + 1 + i'` at offset `G_u·2^a + 1 + i'`. There are no gaps: `S_j = w·Σ_u L_u = w·(N + G)`.

**Query.** As in a4ad8a8b: coins `z_1..z_{A−1}`; `q1 = z`, `q2 = z ⊕ e` with `e_s = [s = s*]` (`q2 = q1` when
`s* = 0`).

**Answer (server `j`, query `q`).** For group `g`, let `x = (q_{gk+1}, …, q_{gk+k})` be its `k` query bits.

1. `f = [|x| ≥ h + 1]` (majority) and `y = x ⊕ f·1^k`, so `|y| ≤ h`.
2. **Two-sided compaction.** Split the positions into a left part `0..h` (`h + 1` positions) and a right part
   `h+1..2h` (`h` positions). The `j`-th one of `y` in the left part, counted from the left, goes to slot `j`. The
   `j`-th one in the right part, counted from the right, goes to slot `h + 1 − j`. If the parts contain `c` and `d`
   ones, slots `1..c` and `h−d+1..h` are occupied, and they are disjoint because `c + d = |y| ≤ h`. So the occupied
   slots carry exactly the positions of the ones of `y`, each once. For slot `j` the circuit outputs
   `idx_j = 1 + (its position)`, or `0` if the slot is empty, and `sel_j = [slot j occupied]`.
3. **Reads of group `g` in every segment `u` with `G_u > g`** (base `b_u`):
   - slot 0 at offset `f·(g+1)·2^a` (that is, `P_{u,g}` if `f = 1`, else `D_u`);
   - slot `j ∈ [1, h]` at offset `sel_j·g·2^a + idx_j` (the row at group position `idx_j − 1` if occupied, else
     `D_u`).

   These are `t = h + 1` reads per group.
4. **Single row** `s` of segment `u`: one read at offset `q_s·(G_u·2^a + 1 + i')` (row `s` if `q_s = 1`, else
   `D_u`).
5. Server 1 also reads `D_u` (offset 0) once per segment.

`Ans_j[u]` is the bitwise XOR of all blocks read for segment `u`. The answer is the `U` segment answers (`w·U` bits).

**Reconstruction.** As in a4ad8a8b: `d[u] = Ans_1[u] ⊕ Ans_2[u]`; output bit `o` of `d[u*]` (one-hot selection of
`o` in every segment, then a multiplexer tree over `u*`).

## 2. Correctness

**Lemma 1 (group contribution).** For a group with query bits `x`, the XOR of the `t` blocks read for it in segment
`u` is

    ⊕_{i : x_i = 1} X_{u,gk+1+i}  ⊕  (h + 1 + |x|)·D_u,

where `m·D` is `D` for odd `m` and `0` for even `m`.

*Proof.* By §1 step 2, the occupied slots read exactly the rows at the positions of the ones of `y`, each once. The
empty slots read `D_u`, and slot 0 reads `P = P_{u,g}` if `f = 1`, else `D_u`. The number of reads of `D_u` is
`m = (1 − f) + (h − |y|)`.

- If `f = 0`, then `y = x`: the rows read XOR to `⊕_{x_i=1} X`, and `m = 1 + h − |x|`.
- If `f = 1`, then `y = ¬x`: the blocks read XOR to `P ⊕ ⊕_{x_i=0} X = ⊕_{x_i=1} X`, and
  `m = h − (k − |x|) = |x| − h − 1`.

In both cases `m ≡ h + 1 + |x| (mod 2)`, since `k = 2h + 1`. ∎

A single row `s` contributes `q_s·X_{u,s} ⊕ (1 + q_s)·D_u`. Summing over segment `u`, with
`|q|_u = Σ_{s ∈ [1, r_u)} q_s` and the constant `c_u = G_u·(h + 1) + e_u`:

    Ans_j[u] = ⊕_{s ∈ [1, r_u), q_{j,s} = 1} X_{u,s}  ⊕  (c_u + |q_j|_u + [j = 1])·D_u.

This has the same form as in a4ad8a8b, and the same argument finishes. Take `u = u*`.

- **`s* ≥ 1`.** `q1` and `q2` differ exactly at `s*`, which lies in `[1, r_{u*})`. The first sums differ by
  `X_{u*,s*}`. `|q2|_{u*} = |q1|_{u*} ± 1`, so the default coefficients `c + |q1| + 1` and `c + |q2|` have the same
  parity. Hence `d[u*] = X_{u*,s*}`.
- **`s* = 0`.** `q1 = q2`, so the first sums are equal and the default coefficients differ by exactly 1. Hence
  `d[u*] = D_{u*} = X_{u*,0}`.

Hence `out = bit o of X_{u*,s*} = x_i` for every database, index and coins: **perfect correctness**. The
reconstruction circuit is that of a4ad8a8b and computes exactly this selection.

**The address circuit computes §1 steps 1–2 (Lemma 2).**

- **Majority.** `popcount` of `2^a − 1` bits is computed recursively: two popcounts of `2^{a−1} − 1` bits, then a
  ripple adder with the middle bit as carry-in. `f` is the carry-out of the top adder, which is
  `[popcount ≥ 2^{a−1}] = [|x| ≥ h + 1]`.
- **Thermometer.** For a sequence `y_0, y_1, …` (the left part in order, or the right part in reverse order),
  `T_i[j] = [|y_0..y_{i−1}| ≥ j]` satisfies `T_{i+1}[j] = T_i[j] ∨ (y_i ∧ T_i[j−1])`, with `T_i[0] = 1` and
  `T_i[j] = 0` for `j > i`. The one-hot `hot(j, i) = [y_i = 1 and exactly j − 1 ones precede it] =
  y_i ∧ T_i[j−1] ∧ ¬T_i[j]`.
  - For `j = i + 1`, `T_i[j] = 0`.
  - For `j = h`, `T_i[h] = 1` together with `y_i = 1` would give more than `h` ones in a part. That is impossible,
    since `|y| ≤ h`, so `hot(h, i) = y_i ∧ T_i[h−1]`.
- **Slots.** Slot `j` collects `hot_L(j, ·)` (left part) and `hot_R(h+1−j, ·)` (right part). At most one of them is
  1. `sel_j = T^L_final[j] ∨ T^R_final[h+1−j]`, which is `[c ≥ j] ∨ [d ≥ h + 1 − j]` = [slot `j` occupied].
- **Index bits.** Bit `b` of `idx_j` is the XOR of the one-hot wires of slot `j` whose position `p` has bit `b` of
  `p + 1` set. With one or zero hot wires at 1, this is bit `b` of `p + 1`, or 0.

**Addresses are in range.** The offsets are at most:

- slot 0: `(g + 1)·2^a ≤ G_u·2^a`;
- slots `j ≥ 1`: `(G_u − 1)·2^a + k < G_u·2^a`;
- single rows: `G_u·2^a + e_u = L_u − 1`.

So every address lies in `[b_u, b_u + L_u) ⊆ [0, ⌈S_j/w⌉)`, and adding the base does not wrap. For a group `g` that
exists in segment `u` (`G_u > g`), the high offset bits (bits `≥ a`) are `sel_j` copied where `g` has a 1, so the
offset is `g·2^a + idx_j` or `0`. `costs.py` checks on every small-case execution that every read address lies inside
the stored structure.

## 3. Privacy

Identical to a4ad8a8b. The servers are deterministic, and their stored structures do not depend on the index.
`q1 = z` is uniform on `{0,1}^{A−1}`, and `q2 = z ⊕ e` with `e` fixed by the index is uniform too: **perfect
privacy**. `costs.py` checks, for every index of the small cases with `A ≤ 8`, that `q2` takes each value exactly
once over the coins.

## 4. Circuits and exact counts

A gate is any function of at most two bits (cost 1). Wires, fan-out and constants are free. Negated literals are
absorbed into the consuming gate's table (`y ∧ T ∧ ¬T'` is two ANDs, the second with a negated input). No circuit
contains a NOT gate, a gate with a constant input, or a gate with two equal inputs. Identical gates (same table, same
inputs) are built once.

### 4.1 Preprocessing: `S_j = w·(N + G)`, `G_P,j = w·(k − 1)·G`

The structure of §1 is written once: rows and `D_u` are copied (wiring), and each parity `P_{u,g}` is a chain of
`k − 1` XORs per bit. `P_j = S_j + G_P,j`.

### 4.2 Answer: `R_j`, `B_j`, `U_j`, `G_A,j`

**Reads.** Per segment: `t` read nodes per group, one per single row, and for server 1 one more. So
`R_2 = t·G + E` and `R_1 = R_2 + U`.

**Distinct blocks, used bits (upper bounds).** `B_j` and `U_j` are claimed as proven upper bounds, not as exact
worst cases: `B_j ≤ R_j` because every distinct block is addressed by at least one read node, and `U_j ≤ w·B_j ≤ w·R_j`
because each read node outputs `w` bits. For segments that are all full the bound is attained (take every group with
`|x| = h + 1`: each group then reads `P_{u,g}` and `h` different rows, and the only read of `D_u` is server 1's
constant read). It need not be attained when the last segment is partial: its single-row query bits are also bits of
a group in the full segments, so "every single row selected" and "every full group at weight `h + 1`" can conflict.
The recorded values are therefore stated as bounds, and the small-case test checks `B_j(simulated worst case) ≤ R_j`.
The small cases `(14, 3, 3, 1)` and `(15, 3, 3, 1)` are such boundaries: there the simulated worst case of server 1
is `B_1 = 10 < R_1 = 11` and `10 < 12`, respectively, and the test checks the bound on them too.

**XOR gates.** Each segment XORs its `R_{j,u}` blocks bitwise: `w·(R_{j,u} − 1)` gates. In total `w·(R_j − U)`.

**Address logic `Λ` (shared by all segments).** The address circuit of group `g` reads only the query bits
`q_{gk+1..gk+k}`, which are the same in every segment. It is built once, for `g = 0..G_max − 1`, and its output
wires fan out to the read offsets of group `g` in every segment that has that group. Group `g`'s circuit has
`Λ1` gates for `g ≥ 1`. For `g = 0` the high offset bits are all zero, so the slot enables and the OR gates feeding
only them are absent, leaving `Λ0`. So `Λ = Λ0 + (G_max − 1)·Λ1`. Groups have disjoint inputs and share no gate.

#### 4.2.1 Majority: `Maj(a)` gates, complement: `k` gates

- `popcount(x)` on `2^a − 1` bits: two halves of `2^{a−1} − 1` bits recursively, plus a ripple adder over `a − 1`
  positions with the middle bit as carry-in. Per position: `t = A ⊕ B`, `s = t ⊕ c`,
  `c' = (A ∧ B) ∨ (c ∧ t)`, which is 5 gates. So `Pop(a) = 2·Pop(a−1) + 5(a−1)`.
- The majority needs only the top carry: 4 gates per position. So `Maj(a) = 2·Pop(a−1) + 4(a−1)`.
- `y_i = x_i ⊕ f`: `k` gates.

#### 4.2.2 Thermometers, one-hots, enables: `Th(a)` (group `g ≥ 1`) or `Th0(a)` (group 0)

Left part, positions `i = 0..h`, chains `j = 1..h`:

- AND `a_{i,j} = y_i ∧ T_i[j−1]` for `2 ≤ j ≤ h`, `j − 1 ≤ i ≤ h` (for `j = 1` it is the wire `y_i`):
  `Σ_{j=2..h}(h − j + 2)` gates;
- OR `T_{i+1}[j] = T_i[j] ∨ a_{i,j}` for `j ≤ i ≤ h` (for `i = j − 1` it is the wire `a_{i,j}`):
  `Σ_{j=1..h}(h − j + 1)` gates;
- one-hot `hot(j, i) = a_{i,j} ∧ ¬T_i[j]` for `j ≤ h − 1`, `j ≤ i ≤ h` (otherwise `hot = a`):
  `Σ_{j=1..h−1}(h − j + 1)` gates.

The right part is the same over `h` positions: `Σ_{j=2..h}(h−j+1) + Σ_{j=1..h}(h−j) + Σ_{j=1..h−1}(h−j)` gates. The
enables `sel_j = T^L_{h+1}[j] ∨ T^R_h[h+1−j]` add `h` gates.

For group 0 these gates are absent: the `h` enables; the `h` final-step left ORs `T^L_{h+1}[·]`, which feed only the
enables; and the `h − 1` final-step right ORs `T^R_h[j]`, `j ≤ h − 1`. (`T^R_h[h]` is the wire `a_{h−1,h}`, which is
also `hot_R(h, h−1)`.) So `Th0 = Th − 3h + 1`. Every remaining gate feeds a one-hot or an enable, and through them
an offset.

#### 4.2.3 Index bits: `Idx(a)` gates (procedure-defined)

Slot `j` can receive the left positions `j − 1..h` and the right positions `h + 1..h + j` (the `(h+1−j)`-th one
from the right is at position `≤ 2h − (h − j) = h + j`). That is `slot_positions(a, j) = [j − 1, h + j]`.

**Procedure** (`index_chains`):

    for each slot j, for each bit b = 0..a−1:
        acc ← none
        for each position p in slot_positions(a, j), increasing:
            if bit b of (p + 1) is 1:
                acc ← hot(slot j, p)              if acc is none
                acc ← XOR(acc, hot(slot j, p))    otherwise
        idx_j bit b ← acc                          (constant 0 if none)

Identical gates are built once. Chains of different bits of the same slot that start with the same terms (for
example positions with `p + 1 = 6, 7`, which have bits 1 and 2 set) share those XOR gates. `Idx(a)` is the number of
distinct XOR gates: for each slot, the number of distinct chain prefixes of length `≥ 2`. Different slots have
different one-hot inputs, so they share nothing.

`costs.py` computes `Idx(a)` by building exactly these chains, slot by slot, on fresh input wires and counting the
gates (`Idx`). It also builds the whole address circuit of one group for `a = 2..7` and checks that its gate count
equals `Λ1` and `Λ0` (`logic_check`). The function computed is stated in Lemma 2. The small-case test
evaluates the built circuit against a direct computation of §1 steps 1–2 for every `x` (`a ≤ 4`) and on 3,000
random `x` plus 8 of every weight (`a = 5, 6, 7`).

### 4.3 Query: `G_Q = 2(A − 1) + Dec(⌊α/2⌋) + Dec(⌈α/2⌉)`; 4.4 Reconstruction: `G_R = 3wU + 2U + Dec(15) − 3`

These are the circuits of a4ad8a8b, unchanged (two half decoders of `s*` and `q2_s = z_s ⊕ e_s` for
`s = 1..A − 1`; `d = Ans_1 ⊕ Ans_2`, a decoder of `o`, `w` ANDs and `w − 1` XORs per segment, and a 3-gate-per-node
multiplexer tree over `u*`).

## 5. No padding (§5)

1. **Stored bits.** Every row block is read when its group's query selects it (or, for single rows, when `q_s = 1`).
   Every parity block is read when its group has `|x| ≥ h + 1`. Every `D_u` is read by server 1 on every execution.
   Every bit of every block read feeds an XOR or an output. There are no gaps or headers.
2. **Message bits.** Every query bit `q_s` changes the read multiset of its group (or single row) for some query, and
   so changes the answer for some database. Every answer bit enters `d` and is selected for some index. No message
   bit equals another on every execution.
3. **Gates.**
   - The XOR gates of blocks depend on both inputs for some database.
   - The address logic is irredundant by construction. Every gate feeds an offset, and replacing it by a constant or
     an input changes the multiset of blocks read for some query. The compaction is two-sided for exactly this
     reason. In a one-sided compaction (all ones counted from the left), late thresholds can be forced to 1 without
     changing the multiset, because the remaining ones then shift to later free slots. In the two-sided version such
     a shift collides with the ones counted from the other side when `|y| = h`, losing a row.
   - `costs.py` tests this mechanically (§6). For every gate of every circuit (preprocessing, query, both answers,
     reconstruction) it tries the replacements `{0, 1, a, ¬a, b, ¬b}` and compares all outputs.
   - There are no NOT gates.
4. **Static duplicate reads.** Two read nodes address the same block only when both read the default `D_u` (or slot
   0 and an empty slot), which depends on the query. Nodes of different segments always address different blocks.
5. **Error-only subcircuits.** None; both errors are zero.

## 6. Cost script and small-case test

`costs.py` (standard library, exact integers) evaluates the closed forms of §0 (`closed_form`, `point`), with
`Idx(a)` built and counted, and lists one native point, `PARAMS = [(30,517,578,125,000, 30, 10)]`. It prints it in
the `depir_point` format (`{"mode": "size", "k": 18}`) and runs the tests (`{"mode": "small_case_test", "k": 18}`,
about 40 s):

- **`small_case_test()`** runs on 11 cases `(N, α, a, κ)` (block width `ω = 2^κ` in place of `w`): (4,2,2,1),
  (6,2,2,1), (7,2,2,1), (8,2,2,2), (8,3,3,1), (13,3,3,1), (16,3,3,1), (16,4,2,1), (26,4,2,1), (28,4,2,1),
  (16,4,4,1). They cover `k = 3, 7, 15`, up to 5 groups per segment (enables used), segments with no group and
  only single rows, partial last segments, and `U = 1, 2`. It asserts that:
  - the built preprocessing, query, answer (both servers) and reconstruction circuits have exactly `G_P`, `G_Q`,
    `G_A,1`, `G_A,2`, `G_R` gates, and that `R_j` and `C_q`, `C_a` match;
  - the simulated worst-case `B_j`, `U_j` (address logic evaluated on every query, `A ≤ 16`) are at most the claimed
    bounds `R_j`, `w·R_j`;
  - every read address is inside the structure on every execution;
  - privacy holds (exhaustive for `A ≤ 8`);
  - the output is correct on every index, on all coin strings (`A ≤ 8`) or 16 coin strings including all-zero and
    all-ones, and on the zero, every unit and 8 random databases. For fixed index and coins every circuit is
    XOR-linear in the data, so the unit databases prove every database;
  - the single-gate ODC scan finds nothing. Executions include every pattern of every group (`k ≤ 7`) or
    boundary-weight patterns (`k = 15`). A replacement flagged on this sample is re-tested on every coin string
    (`A ≤ 16`) with 10 random databases. A replacement is harmless only if no execution changes, so testing a subset
    can only over-report.
- **`logic_check()`**: the gate counts `Λ1`, `Λ0` and the function of the address circuit (Lemma 2) for `a = 2..7`
  (§4.2.3).

## 7. Relation to published work

- **Source.** The two-server square scheme of Chor, Goldreich, Kushilevitz and Sudan (JACM 1998), with the
  default-read selection of my submission a4ad8a8b. Storing XORs of row subsets to save server work is the
  preprocessing idea of Beimel, Ishai and Malkin (CRYPTO 2000).
- **What is new here.**
  1. One parity block per group of `k = 2^a − 1` rows, with the complement rule (read `P` and the unselected rows),
     which halves the reads at storage `(1 + 1/k)·n`.
  2. Padding to a fixed `t` reads with default reads, whose parity is forced by `k` odd, so the cancellation of
     a4ad8a8b still applies.
  3. The two-sided compaction circuit, whose slot order is canonical enough to be irredundant.
  4. Sharing one address circuit across all segments.
  5. Exact circuits and counts.

  At `n = 10^18`, `W = 1.00098·n` at `S = 1.00098·n`. The default-read scheme has `W ≈ 2n` at `S = n`, and the
  textbook square scheme `W ≈ 3n`.
