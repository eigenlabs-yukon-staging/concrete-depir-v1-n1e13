# Split full download with a storage-access client circuit

> Written against `rules.md` revision 6.4, sections 2 to 8. Every cost below is exact for the circuits described.
> `costs.py` evaluates the cost theorem (§4) and lists the native point (§6). No prior result is cited.

Notation. `w = 32768` (one block). For a database `x ∈ {0,1}^{n0}`, `x_t` is bit `t` (`0 ≤ t < n0`). Bit strings and
wire vectors are least significant bit first. `ℓ = ⌈log₂ n0⌉ = bitlength(n0 − 1)` is the width of the index.
`[P]` is 1 if `P` holds and 0 otherwise.

## 0. Theorem

**Theorem.** Let `n0 ≥ 3` and `b ≥ 1` be integers with `2^b < n0`. Put

    h1 = ⌈n0/2⌉,  h2 = ⌊n0/2⌋,  G = 2^b,  K = ⌈n0/G⌉,  r = n0 − (K − 1)·G   (so K ≥ 2 and 1 ≤ r ≤ G),
    dec(1) = 0,   dec(β) = 2^β + dec(⌈β/2⌉) + dec(⌊β/2⌋)  for β ≥ 2.

There is a two-server PIR scheme for databases of `n0` bits with **perfect correctness and perfect privacy** whose
circuits have, for server `j ∈ {1, 2}`,

| Quantity | Value |
|---|---|
| `S_j` (bits stored) | `h_j` |
| `R_j` (read nodes) | `⌈h_j / w⌉` |
| `B_j` (distinct blocks read) | `⌈h_j / w⌉` |
| `U_j` (distinct stored bits used) | `h_j` |
| `G_A,j` (answer gates) | `0` |
| `G_P,j` (preprocessing gates) | `0` |
| `C_q,j` (query bits) | `0` |
| `C_a,j` (answer bits) | `h_j` |

and, for the client,

    G_Q = 0,
    G_R = dec(b) + (K − 1)·(2G − 1) + [r ≥ 2]·(2r − 1) + 3·(K − 1).

All of these are exact values (not bounds). Hence

    W = w·⌈h1/w⌉,   S = h1,   C = h1,   L = G_R,   P = h1,

with error bounds `ε_c = ε_p = 0` (declared `"perfect"` / `"p"`). Every count is a **closed form** (no count in
this submission is procedure-defined): the closed form of `G_R` is proved in §4.4 (Lemmas 1 and 2) and `costs.py`
evaluates exactly this closed form (`GR_closed`). As an additional check, `small_case_test()` builds the circuit of
§4.4 (`build_reconstruct(n0, b)`) at small parameters and confirms both its size against the closed form and its
function.

**Listed point** (`costs.py`, id `split13_b22`): `n0 = 10^13`, `b = 22`. Then `h1 = h2 = 5·10^12`,
`R_j = B_j = 152,587,891`, `G = 4,194,304`, `K = 2,384,186`, `r = 3,317,760`, `dec(22) = 4,198,672`, and

    G_R = dec(22) + (K − 1)(2G − 1) + (2r − 1) + 3(K − 1)
        = 4,198,672 + 2,384,185·8,388,607 + 6,635,519 + 7,152,555
        = 4,198,672 + 19,999,990,980,295 + 6,635,519 + 7,152,555 = 20,000,008,967,041.

(`dec(22) = 2^22 + 2·dec(11)`, `dec(11) = 2^11 + dec(6) + dec(5) = 2048 + 88 + 48 = 2184`, `dec(6) = 64 + 2·dec(3) =
88`, `dec(5) = 32 + dec(3) + dec(2) = 48`, `dec(3) = 8 + dec(2) + dec(1) = 12`, `dec(2) = 4`, `dec(1) = 0`; so
`dec(22) = 4,194,304 + 4,368 = 4,198,672`.)

At the grid size `n = 10^13` the board applies the padding conversion (rules §5.1) with `n0 = n` (nothing is
padded), so the candidate is the native point itself:

| Cost | Value |
|---|---|
| `W` | `32768 · 152,587,891 = 5,000,000,012,288` |
| `S` | `5,000,000,000,000` (`= n/2`, the floor of rules §4.3) |
| `C` | `5,000,000,000,000` |
| `L` | `20,000,008,967,041` |
| `P` | `5,000,000,000,000` |

`b = 22` is the value of `b` that minimises `G_R` at `n0 = 10^13` (`costs.py` can tabulate `GR_closed(10**13, b)`;
for example `b = 21` gives `20,000,011,637,197` and `b = 23` gives `20,000,010,779,247`).

## 1. The scheme

**Index.** The client holds `i ∈ [0, n0)` as `ℓ` wires `i_0, …, i_{ℓ−1}` (rules §3). Write `lo = i mod 2^b` (the
wires `i_0..i_{b−1}`) and `hi = ⌊i / 2^b⌋` (the wires `i_b..i_{ℓ−1}`); both are wiring. Since `n0 − 1 ≥ 2^b`,
`ℓ > b`, and `hi ∈ [0, K)` has `bitlength(K − 1) = ℓ − b` bits.

**Data structures (preprocessing).** Server 1 stores `DS_1 = (x_0, …, x_{h1−1})` and server 2 stores
`DS_2 = (x_{h1}, …, x_{n0−1})`, in this order: bit `t` of `DS_j` is position `t` of its structure, so block `u` of
`DS_j` holds positions `[u·w, (u+1)·w)`. `S_j = h_j` and `S_1 + S_2 = n0`. The preprocessing circuit is pure wiring
(each stored bit is a database input wire), so `G_P,j = 0` and `P_j = S_j + G_P,j = h_j`. The two servers keep no
other state and use no coins.

**Query.** The client sends nothing: `q_1` and `q_2` are the empty string (`C_q,j = 0`). The query circuit has no
gates (`G_Q = 0`) and uses no coins.

**Answer.** Server `j` has `R_j = ⌈h_j / w⌉` read nodes; read node `u` (`0 ≤ u < R_j`) has the empty offset and the
constant base `u`, so it reads block `u` of `DS_j`. All addresses lie in `[0, ⌈S_j/w⌉)` (rules §3). The answer
`a_j` is the first `h_j` output wires of these reads in order, i.e. `a_j = DS_j` (`C_a,j = h_j`). The positions at or
beyond `S_j` in the last block are constant zeros that are not stored (rules §3) and are not part of the answer. The
answer circuit has no gates: `G_A,j = 0`.

**Reconstruction.** The client forms `y = a_1 ‖ a_2`, which is exactly `x` (`y_t = x_t` for every `t < n0`), and
outputs `y_i` with the storage-access circuit of §4.4.

## 2. Correctness

For every database `x` and index `i < n0`: `a_1 ‖ a_2 = DS_1 ‖ DS_2 = x`, and the circuit of §4.4 outputs `y_i` for
every `i < n0` and every `y ∈ {0,1}^{n0}` (Lemma 3 below). So the client outputs `x_i` on every execution; there are
no coins at all. **Correctness is perfect** (`ε_c = 0`).

## 3. Privacy

Server `j`'s view consists of `DS_j` (a fixed function of `x`), its (empty) coins, the query `q_j`, the blocks it
reads and its answer. The query is the empty string for every index, the read addresses are constants, and the
answer equals `DS_j`. Hence for every `x` the view is one fixed value, identical for all indices `i, i'`: the
statistical distance is 0 and **privacy is perfect** (`ε_p = 0`) for each server.

## 4. Circuits and exact counts

A gate is any function of at most two input bits (cost 1); wires, fan-out and constants are free (rules §3). The
builder in `costs.py` (`Circuit.gate`) follows the conventions of `checkers/reference_circuits.py` (a gate is
`("g", table, a, b)`, identical gates merge), carries every negation as a literal polarity that is absorbed into the
truth table of the consuming gate, and asserts that it is never fed a constant, two equal wires or a degenerate
table. Consequently the reconstruction circuit contains **no NOT gate and no constant**.

### 4.1 Preprocessing: `G_P,j = 0`

`DS_j` is a sub-vector of the database input; storing it costs `S_j` (rules §3) and no gate.

### 4.2 Answer: `G_A,j = 0`, `R_j = B_j = ⌈h_j/w⌉`, `U_j = h_j`

The `R_j` read nodes have the distinct constant addresses `0, …, R_j − 1`, so on every execution they address
`R_j` distinct blocks (`B_j = R_j`; no static duplicate read). Every stored position `t < h_j` is an output wire of
read `⌊t/w⌋` and is an answer bit, so it feeds an output on every execution: `U_j = h_j = S_j`.

### 4.3 Query: `G_Q = 0`

There is no query circuit beyond producing two empty strings.

### 4.4 Reconstruction: `G_R` (closed form; the circuit is built by `build_reconstruct(n0, b)` for the tests)

Inputs: the `ℓ` index wires and the `n0` answer wires `y_0, …, y_{n0−1}` (`y = a_1 ‖ a_2`). Output: `y_i`.

1. **Decoder.** `decoder(β bits)` returns `2^β` literals `e_k = [bits = k]`, `k ∈ [0, 2^β)`:
   - `β = 1`: the literals `e_0 = ¬bit` and `e_1 = bit`, with no gate (the negation is a polarity only);
   - `β ≥ 2`: decode the low `h = ⌈β/2⌉` bits to `e^L` and the high `⌊β/2⌋` bits to `e^H` recursively, and set
     `e_k = e^L_{k mod 2^h} ∧ e^H_{⌊k/2^h⌋}`: one AND gate each, polarities absorbed, `2^β` gates.

   Apply it to `i_0..i_{b−1}`, giving `e_k = [lo = k]` for `k < G`. Gate count `dec(b)`.
2. **Groups.** Group `g ∈ [0, K)` holds positions `gG + k` for `k < size_g`, where `size_g = G` for `g < K − 1`
   and `size_{K−1} = r`. If `size_g ≥ 2`:
   `y'_g = t_{g,0} ∨ t_{g,1} ∨ … ∨ t_{g,size_g−1}` with `t_{g,k} = e_k ∧ y_{gG+k}` (one gate each, the polarity of
   `e_k` absorbed when `b = 1`) and a left-to-right chain of `size_g − 1` OR gates: `2·size_g − 1` gates. If
   `size_{K−1} = r = 1`: `y'_{K−1} = y_{(K−1)G}` (a wire, no gate).
3. **Selection.** A tree of 2-way multiplexers `MUX(s, a, b) = a ⊕ (s ∧ (a ⊕ b))` (3 gates) over
   `y'_0, …, y'_{K−1}`, indexed by `hi`: at level `λ` (select wire `i_{b+λ}`) the items are paired `(2a, 2a+1)` and
   an odd last item is passed up unchanged (the shape of the reference `build_mux_tree`). It has `K − 1`
   multiplexers, `3(K − 1)` gates, and outputs `y'_{hi}` for every `hi < K`.

**Lemma 1 (decoder count and function).** `decoder(β)` computes `e_k = [bits = k]` and has exactly `dec(β)` gates.
*Proof.* Induction on `β`. For `β = 1` it is two literals. For `β ≥ 2`, `[bits = k]` is the AND of
`[low bits = k mod 2^h]` and `[high bits = ⌊k/2^h⌋]`. The `2^β` top gates have pairwise different input pairs
(different `(k mod 2^h, ⌊k/2^h⌋)`), they are different from every gate of the two sub-decoders (whose inputs are
disjoint sets of index bits or their gates), and the sub-decoders act on disjoint index bits so none of their gates
coincide. No input is a constant and no two inputs of a gate are equal or complementary, so nothing folds or
merges: `dec(β) = 2^β + dec(⌈β/2⌉) + dec(⌊β/2⌋)`. ∎

**Lemma 2 (count).** `build_reconstruct(n0, b)` has exactly
`G_R = dec(b) + (K−1)(2G−1) + [r ≥ 2](2r − 1) + 3(K−1)` gates, and every one of them feeds the output.
*Proof.* The three parts have `dec(b)`, `Σ_g (2·size_g − 1)` over groups with `size_g ≥ 2` (`= (K−1)(2G−1) +
[r ≥ 2](2r−1)`; full groups have `size_g = G ≥ 2`), and `3(K−1)` gates. Every group gate has a database wire input
that no other gate of steps 2–3 takes in the same role (`t_{g,k}` is the only AND on `y_{gG+k}`; each OR has a
distinct pair of inputs; each multiplexer has a distinct pair of items), so no two gates merge and none folds.
*Every gate feeds the output:* the selection tree uses every `y'_g`; each `y'_g` uses every `t_{g,k}` of its group;
group 0 is a full group (`K ≥ 2`) and uses every `e_k`, `k < G`, which use every decoder gate. ∎

**Lemma 3 (function).** For every `i < n0` and every `y ∈ {0,1}^{n0}`, the output is `y_i`.
*Proof.* Let `g = hi`, `k = lo`, so `i = gG + k` and `k < size_g` (because `i < n0`). By Lemma 1 exactly one `e_k`
is 1, so `y'_g = y_{gG+k} = y_i` (also when `size_g = 1`, where `k = 0`). The multiplexer tree outputs `y'_{hi}`:
at each level the select bit is the corresponding bit of `hi`, items `2a, 2a+1` stand for the index blocks
`[2a·2^λ, (2a+1)·2^λ)` and `[(2a+1)·2^λ, (2a+2)·2^λ)`, and an odd last item stands for the only non-empty block
left. ∎

**No padding (rules §5).**
1. *Stored bits:* every stored bit is an answer bit (§4.2), so it feeds an output on every execution; there are no
   alignment gaps, headers or copies.
2. *Message bits:* queries are empty. The answer bits are the stored bits; the client's output depends on answer
   bit `y_t` when `i = t` (Lemma 3), so no answer bit is ignored on every execution. Two answer bits are equal on
   every execution only if they hold the same database bit, which never happens (they hold distinct positions of
   an arbitrary database).
3. *Gates and reads:* reads are needed (each carries distinct database positions that are output). For the gates
   (all of them reconstruction gates) the single-gate replacements of rules §5 kind 3 all change the output on some
   execution:
   - `t_{g,k} = e_k ∧ y_{gG+k}`: at `i = gG+k` the output equals `t_{g,k} = y_i`. Replacing it by `0`, `1`, `e_k`
     or `¬e_k` (which are constant at this `i`) is wrong for one of `y_i = 0, 1`; replacing it by `¬y_{gG+k}` is
     wrong at the same `i`; replacing it by `y_{gG+k}` is wrong at `i = gG + k'` for any other `k' < size_g`
     (`size_g ≥ 2`) with `y` the unit vector at `gG+k`.
   - an OR gate `u = v ∨ t_{g,j}` of group `g` (`v` the chain so far, holding `t_{g,0..j−1}`): at `i ∈ group g` the
     output equals the chain's final OR, which is monotone in `u`. Replacing `u` by `0`/`1`/`¬v`/`¬t` is wrong at
     `i = gG` with `y = 0` or `y = e_{gG}` (the unit vector); by `v` it is wrong at `i = gG + j`, `y = e_{gG+j}`; by
     `t_{g,j}` it is wrong at `i = gG`, `y = e_{gG}`.
   - a multiplexer `(d = A ⊕ B, m = s ∧ d, o = A ⊕ m)` whose items `A`, `B` stand for the non-empty index blocks
     `I_A`, `I_B` (its select `s` is the index bit separating them): for `i ∈ I_A ∪ I_B` the output of the whole
     tree equals `o`. Fix `i_A ∈ I_A`, `i_B ∈ I_B` and the four executions
     X = (`i_B`, `y = e_{i_B}`): `A=0, B=1, s=1, d=1, m=1, o=1`;
     Y = (`i_A`, `y = e_{i_A}`): `A=1, B=0, s=0, d=1, m=0, o=1`;
     Z = (`i_B`, `y = 0`): `A=B=0, s=1, d=m=o=0`;
     U = (`i_B`, `y = e_{i_A} + e_{i_B}`): `A=B=1, s=1, d=m=0, o=1`.
     Each replacement gives a wrong output on one of them:
     `d → 0` (X), `d → 1` (Z), `d → A` (X), `d → ¬A` (Z), `d → B` (U), `d → ¬B` (Z);
     `m → 0` (X), `m → 1` (Y), `m → s` (U), `m → ¬s` (Y), `m → d` (Y), `m → ¬d` (U);
     `o → 0` (X), `o → 1` (Z), `o → A` (X), `o → ¬A` (Z), `o → m` (Y), `o → ¬m` (Z).
   - a decoder gate: the top gate `e_k` is used by `t_{0,k}` (group 0 is full). Replacing it by `0` is wrong at
     `i = k`, `y = e_k`; by `1`, by an input literal `e^L`/`e^H` (which is 1 at some `k' ≠ k` in group 0, as all
     `2^b` values of `lo` occur in group 0) or by a negated input literal (which is 1 at some `k' ≠ k`) it is wrong at
     that `i = k'` with `y = e_k`; and a negated input is 0 at `i = k`, wrong there with `y = e_k`. An inner
     decoder gate is a top gate of a sub-decoder; replacing it changes some `e_k` on some value of `lo`, which is
     wrong by the previous sentence.

   **Mechanical check.** The protected scanner `checkers/odc_scan.py` (`scan_circuit_odc`, with both
   `full=False` — replacements `{0, 1, a, ¬a, b, ¬b}` and absorbable NOTs — and `full=True` — every non-descendant
   existing wire and its negation), run on `build_reconstruct(n0, b)` for every `3 ≤ n0 ≤ 13` and every
   `1 ≤ b ≤ 4` with `2^b < n0` (50 scans), with the database wires treated as index wires and every
   `(i, x) ∈ [0, n0) × {0,1}^{n0}` as a valid input, reports **zero** removable gates and zero absorbable NOTs.
4. *Static duplicate reads:* the read addresses are distinct constants.
5. *Error-only subcircuits:* none; the scheme has no error.

## 5. The cost script

`costs.py` (standard library, exact integers, deterministic):

- `point(n0, b)` returns exactly the per-server values and `G_Q`, `G_R` of the theorem (`GR_closed` is the closed
  form; `dec` its recursion).
- `build_reconstruct(n0, b)` builds the circuit of §4.4; it is used only by the small-case test, which checks that the
  built circuit has exactly `GR_closed(n0, b)` gates and computes `x_i`. The listed point's `G_R` is the closed form.
- `small_case_test()` (run in the Yukon initial run `{"mode": "small_case_test"}`):
  - for all 28 pairs `3 ≤ n0 ≤ 14`, `1 ≤ b ≤ 4`, `2^b < n0`: builds the circuit, asserts that its size equals
    `GR_closed(n0, b)`, and evaluates it on **every** index `i < n0` and **every** database `x ∈ {0,1}^{n0}`
    (bit-sliced over all `2^{n0}` databases) against `x_i`;
  - for 58 larger pairs (`n0 ∈ {33, 64, 65, 97, 130, 257, 300, 513, 1000, 1025}`, `b ≤ 6`, covering `r = 1`,
    `r = G` and `1 < r < G`): asserts the size equals the closed form and evaluates every index on 66 databases
    (all-zero, all-one and 64 pseudo-random ones);
  - for every `1 ≤ b ≤ 16` builds `decoder(b)`, asserts it has `dec(b)` gates, and for `b ≤ 12` checks it on every
    input value. This covers every width reached by the recursion of the listed point's `decoder(22)`
    (`22 → 11 + 11`, `11 → 6 + 5`, `6 → 3 + 3`, `5 → 3 + 2`, `3 → 2 + 1`, `2 → 1 + 1`); the top level of
    `decoder(22)` (`2^22` AND gates on pairs of 11-bit one-hot outputs) is the same code path and is not built in
    the sandbox only to stay within its 512 MB memory limit;
  - asserts that the listed point uses the same closed form.
  The small cases run the same `build_reconstruct`, `decoder` and `mux_tree` code that defines the counted circuit
  at the listed point, and between them exercise every branch of it that the listed point uses (groups of size
  `G`, a last group of size `1 < r < G`, odd item counts in the multiplexer tree, recursive decoder splits).
  The cases with `r = 1` exercise the size-1 branch (not used by the listed point).
- `{"mode": "size", "k": 13}` prints the native point in the cdp1 decimal-string format.

The run takes about 10 s and under 40 MB.

## 6. Native point and nominations

One native point, `split13_b22` (`n0 = 10^13`, `b = 22`), with the values in §0. No direct sums are nominated.
At `n = 10^13` it is served by padding with `n0 = n` (rules §5.1); the protected `depir_point` check recomputes
`(W, S, C, L, P) = (5,000,000,012,288; 5,000,000,000,000; 5,000,000,000,000; 20,000,008,967,041;
5,000,000,000,000)`. It satisfies `⌈n/2⌉ ≤ S ≤ max(1000n, 10^14)` with equality on the left.

What the point contributes at `n = 10^13`: it reaches the storage floor `S = ⌈n/2⌉` and the preprocessing floor
`P = ⌈n/2⌉` (any candidate has `P ≥ S ≥ ⌈n/2⌉`), and it is a feasible point for the storage budgets `σ = 1, 1.1, 2, 4`
(`S ≤ n`), with `W ≈ n/2`. *Non-normative remark (not part of the theorem or of any claim):* a standard argument suggests `W ≈ n/2` is essentially the best possible for a scheme that stores
each database bit only once: if a stored bit is read by neither server with probability `p`, the answer is wrong
with probability about `p/2` for some database, so the two servers' read probabilities of every stored position must
sum to almost 1, and the larger server reads at least about half the bits.

## 7. Relation to published work

- **Source.** Downloading the whole database is the trivial PIR scheme (Chor, Goldreich, Kushilevitz, Sudan, *Private
  Information Retrieval*, FOCS 1995 / JACM 1998). Splitting it between the two servers, so that each stores and
  sends only its half, is the folklore observation that two non-colluding servers storing disjoint halves give a
  perfectly private scheme with `S = ⌈n/2⌉`. The reconstruction circuit is the classical `2N + O(√N)` construction
  for the storage-access (multiplexer) function: decode the low index bits to a one-hot vector, AND-OR inside
  groups, and multiplex the group results by the high index bits (Klein and Paterson, *Asymptotically optimal
  circuit for a storage access function*, IEEE Trans. Computers 1980; Paul's `2N − O(1)` lower bound, 1977, shows
  the leading term `2N` cannot be improved).
- **What is new here.** The exact concrete costs in the rules' model, the block layout, the explicit irredundant
  circuits with exact gate counts, and the choice `b = 22` at `n0 = 10^13`. The client's `2N + O(√N)` circuit is
  about `1/3` cheaper than the `3(N − 1)` multiplexer tree of the full-download example in rules §4.2. No new
  mathematical claim beyond these counts is made.
