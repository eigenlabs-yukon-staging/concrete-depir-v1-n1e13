# Half-storage finite differences, split download, and their direct sums (n = 10^13)

> Written against `rules.md` revision 6.4, sections 2 to 8. Every cost below is exact for the circuits described.
> No prior result is cited: the submission is self-contained. Part A of `costs.py` and Appendix A reproduce, with
> attribution, the query circuit of the challenge's starter submission (Apache-2.0); everything else is new.
> All numbers in this document are generated from `costs.py` and `checkers/depir_point.py`.

Notation. `w = 32768` (one block). `C(a, b)` is a binomial coefficient (zero if `b < 0` or `b > a`),
`V(m, r) = Σ_{s=0..r} C(m, s)`, `[m] = {0, …, m−1}`. For `U ⊆ [m]`, `1_U ∈ {0,1}^m` is its indicator vector, and
`int(y) = Σ_p y_p 2^p`. `|y|` is the Hamming weight, `¬y = y ⊕ 1^m`. All arithmetic on bits is over F₂. `[P]` is 1
if `P` holds and 0 otherwise. Wire vectors are least significant bit first. `ball(m, r)` is the list of sets
`E ⊆ [m]` with `|E| ≤ r`, ordered by size and then lexicographically (as sorted tuples).

## Summary

The submission proves two cost theorems and nominates four direct sums at `n = 10^13`:

* **Theorem I (split full download).** The servers store disjoint halves of the database and send them whole. The
  client selects `x_i` with a `2N + O(√N)` storage-access circuit.
* **Theorem II (half-storage finite differences, "FDH").** This is the two-server finite-difference scheme with
  `m ≡ 3 (mod 4)` variables and even degree `D = (m+1)/2`. Each server stores the evaluations only at the points of
  weight at least `D`, which are exactly half of the cube. They sit at address `ψ(y) = (y_p ⊕ ¬y_{m−1})_{p<m−1}`,
  which identifies `y` with `¬y`. A read then costs only `2(m−1)` gates per server for all addresses together. The
  client masks out the blocks whose point falls outside the stored half, using a weight-threshold circuit. The query
  circuit is the starter's colex unranking circuit, applied unchanged to the complement subset of size
  `D' = (m−1)/2`, which is odd.

Nominated direct sums `(X, a, Y, b)` and their candidates at `n = 10^13` (computed by `checkers/depir_point.py`;
the last column lists the storage budgets `σ` of rules §6.2 for which the candidate is feasible):

| Candidate | `W` | `S` | `C` | `L` | `P` | feasible `σ` |
|---|---:|---:|---:|---:|---:|---|
| `1×fdh31 + split_151898890240` | `451,501,850,684` | `35,260,321,533,952` | `451,501,821,983` | `1,289,087,606,091` | `440,640,657,199,104` | 4, 16, 64 |
| `8×fdh27 + split_4741837004800` | `2,707,937,132,960` | `19,963,104,546,816` | `2,707,937,120,283` | `10,366,238,662,623` | `192,639,427,235,840` | 2, 4, 16, 64 |
| `52×fdh23 + split_7696145620992` | `4,095,993,809,136` | `10,994,898,391,040` | `4,095,993,794,583` | `16,040,020,794,327` | `69,110,552,809,472` | 1.1, 2, 4, 16, 64 |
| `43×fdh23 + split_8094889648128` | `4,252,456,421,220` | `9,957,319,823,360` | `4,252,456,407,063` | `16,725,403,363,298` | `58,014,495,592,448` | 1, 1.1, 2, 4, 16, 64 |

The first row is the headline (claims 1–5). Relative to `n`, the four candidates have `(W/n, S/n)` =
`(0.0452, 3.5260)`, `(0.2708, 1.9963)`, `(0.4096, 1.0995)` and `(0.4252, 0.9957)`.

---

# Part I. Split full download (Theorem I)

**Theorem I.** Let `n0 ≥ 3` and `b ≥ 1` be integers with `2^b < n0`. Put `h1 = ⌈n0/2⌉`, `h2 = ⌊n0/2⌋`, `G = 2^b`,
`K = ⌈n0/G⌉`, `r = n0 − (K − 1)·G` (so `K ≥ 2`, `1 ≤ r ≤ G`), `dec(1) = 0` and
`dec(β) = 2^β + dec(⌈β/2⌉) + dec(⌊β/2⌋)` for `β ≥ 2`. There is a two-server PIR scheme for `n0`-bit databases with
perfect correctness and perfect privacy whose circuits have, for each server `j ∈ {1, 2}`,

    S_j = h_j,  R_j = B_j = ⌈h_j / w⌉,  U_j = h_j,  G_A,j = 0,  G_P,j = 0,  C_q,j = 0,  C_a,j = h_j,

and `G_Q = 0`, `G_R = dec(b) + (K − 1)(2G − 1) + [r ≥ 2](2r − 1) + 3(K − 1)`. All values are exact, and all are
closed forms (none is procedure-defined).

**I.1 Scheme.** Server 1 stores `DS_1 = (x_0, …, x_{h1−1})` and server 2 stores `DS_2 = (x_{h1}, …, x_{n0−1})`.
Bit `t` of `DS_j` is at position `t`, so block `u` holds positions `[u·w, (u+1)·w)`. Preprocessing is wiring
(`G_P,j = 0`). The queries are empty strings (`C_q,j = 0`, `G_Q = 0`, no coins). Server `j` has `⌈h_j/w⌉` read
nodes with empty offset and constant bases `0, 1, …`. Its answer is the first `h_j` read-output wires, i.e.
`a_j = DS_j`: no gates, distinct addresses (`B_j = R_j`), and every stored bit is an answer bit (`U_j = S_j`).
Positions at or beyond `S_j` in the last block are constant zeros (rules §3) and are not part of the answer. The
client forms `y = a_1 ‖ a_2 = x` and outputs `y_i` with the circuit of I.2.

**I.2 Reconstruction circuit** (index `i`: `ℓ = bitlength(n0 − 1)` wires; `lo = i mod 2^b`, `hi = ⌊i/2^b⌋`, both
wiring, `hi < K`, and `hi` has `bitlength(K − 1) = ℓ − b` bits):
1. *Decoder* of `lo` into the one-hot literals `e_k = [lo = k]`, `k < G`. For `β = 1` these are the literals `¬bit`
   and `bit` (no gate). For `β ≥ 2`, decode the low `⌈β/2⌉` and the high `⌊β/2⌋` bits recursively, then
   `e_k = e^L_{k mod 2^{⌈β/2⌉}} ∧ e^H_{⌊k/2^{⌈β/2⌉}⌋}` (`2^β` AND gates, with polarities absorbed into the
   tables). Count `dec(b)`.
2. *Groups* `g < K` of positions `gG + k`, `k < size_g` (`size_g = G` for `g < K−1`, `size_{K−1} = r`):
   `y'_g = OR_k (e_k ∧ y_{gG+k})`, with `size_g` ANDs and a chain of `size_g − 1` ORs. A last group of size
   `r = 1` is the wire `y_{(K−1)G}`.
3. *Selection*: a multiplexer tree `MUX(s, a, b) = a ⊕ (s ∧ (a ⊕ b))` over `y'_0..y'_{K−1}`, using the bits of
   `hi`. Items are paired `(2a, 2a+1)` per level and an odd last item passes up. That is `K − 1` multiplexers, or
   `3(K − 1)` gates.

**I.3 Proofs.** *Function:* with `g = hi`, `k = lo` we have `k < size_g`, since `i < n0`. Exactly one `e_k` is 1,
so `y'_g = y_i`, and the tree outputs `y'_{hi}`. Hence the output is `x_i` on every execution: correctness is
perfect. *Privacy:* each server's view is `DS_j`, a fixed function of `x`, for every index, so privacy is perfect.
*Count:* the decoder has `dec(b)` gates by induction. Its top gates have pairwise different input pairs, the
sub-decoders act on disjoint index bits, no input is constant, and no two inputs are equal or complementary.
Groups contribute `Σ_{size_g ≥ 2} (2·size_g − 1) = (K−1)(2G−1) + [r ≥ 2](2r−1)` and selection `3(K−1)`. No two
gates merge: every AND has its own database wire, every OR and multiplexer has a distinct input pair. Every gate
feeds the output: group 0 is full (`K ≥ 2`) and uses every `e_k`, and the tree uses every `y'_g`.
*No padding:*
1. Every stored bit is an answer bit.
2. The output depends on answer bit `y_t` at `i = t`, and no two answer bits are always equal.
3. Single-gate replacements by `{0, 1, a, ¬a, b, ¬b}` all change the output on some execution:
   - for `t_{g,k} = e_k ∧ y_{gG+k}`, use `i = gG+k` and unit vectors (for the replacement by `y_{gG+k}`, use another
     `k'` of the same group, which exists because `size_g ≥ 2`);
   - for an OR gate `v ∨ t_{g,j}`, use `i = gG` or `i = gG + j` with zero or unit vectors;
   - for a multiplexer `(d = A ⊕ B, m' = s ∧ d, o = A ⊕ m')` with non-empty index blocks `I_A`, `I_B`, use the
     executions (`i_B`, `e_{i_B}`), (`i_A`, `e_{i_A}`), (`i_B`, `0`) and (`i_B`, `e_{i_A} + e_{i_B}`). They give
     `(A, B, s, d, m', o) = (0,1,1,1,1,1)`, `(1,0,0,1,0,1)`, `(0,0,1,0,0,0)` and `(1,1,1,0,0,1)`, and each of the 18
     replacements is wrong on one of them;
   - for decoder gates: replacing `e_k` changes `t_{0,k}` on some value of `lo`.
4. There are no duplicate reads and no error.

The protected scanner `checkers/odc_scan.py` (`full=False` and `full=True`), with the database wires as inputs,
finds zero removable gates on all 50 circuits `3 ≤ n0 ≤ 13`, `1 ≤ b ≤ 4`. `costs.py` (Part B) evaluates the closed
form. Its test builds the circuit for 28 small pairs, checks size and function on every index and every database,
and does the same on 58 larger pairs with 66 databases each.

**I.4 Listed split native points** (`b` minimises `G_R` at each `n0`; each point is the second part `Y` of one
nominated direct sum, with `n0 = 10^13 − a·n0_X`):

| id | `n0` | `b` | `K` | `r` | `dec(b)` | `G_R` | `S_1`, `S_2` | `R_1 = R_2` |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| `split_151898890240` | `151,898,890,240` | 19 | `289,725` | `73,728` | `525,992` | `303,798,885,919` | `75,949,445,120`, `75,949,445,120` | `2,317,794` |
| `split_4741837004800` | `4,741,837,004,800` | 22 | `1,130,543` | `172,032` | `4,198,672` | `9,483,680,469,355` | `2,370,918,502,400`, `2,370,918,502,400` | `72,354,691` |
| `split_7696145620992` | `7,696,145,620,992` | 22 | `1,834,905` | `434,176` | `4,198,672` | `15,392,299,110,463` | `3,848,072,810,496`, `3,848,072,810,496` | `117,433,863` |
| `split_8094889648128` | `8,094,889,648,128` | 22 | `1,929,973` | `368,640` | `4,198,672` | `16,189,787,354,871` | `4,047,444,824,064`, `4,047,444,824,064` | `123,518,214` |

(`G_A = G_P = C_q = G_Q = 0`, `U_j = C_a,j = S_j`, `B_j = R_j`; both error bounds perfect.)

---

# Part II. Half-storage finite differences (Theorem II)

## II.0 Theorem

**Theorem II.** Let `m` be an integer with `m ≡ 3 (mod 4)` and `m ≥ 7`. Put

    D = τ = (m + 1)/2   (even),   D' = m − D = (m − 1)/2   (odd, 3 ≤ D' ≤ m/2),   r1 = D/2 − 1,   r2 = D/2,
    V1 = V(m, r1),  V2 = V(m, r2),  n0 = w·C(m, D).

There is a two-server PIR scheme for databases of `n0` bits with **perfect correctness and perfect privacy** whose
circuits have, for server `j ∈ {1, 2}` (with `V_j = V(m, r_j)`),

| Quantity | Value |
|---|---|
| `S_j` | `w·2^{m−1}` |
| `R_j` | `V_j` |
| `B_j` | `V_j` |
| `U_j` | `w·V_j` |
| `G_A,j` | `2(m − 1)` |
| `G_P,j` | `w·Z(m, D)` |
| `C_q,j` | `m` |
| `C_a,j` | `w·V_j` |

and, for the client,

    G_Q = Q(m, D'),
    G_R = Σ_{s=2..r2} C(m, s) + Σ_{j=1,2} [ Θ(m, τ − r_j, τ + r_j) + Tr(m, r_j) + V_j − 1 ]
          + w·(V1 + V2) + w·(V1 + V2 − 1) + 3(w − 1),

where

    Z(m, D) = Σ_{p=0..m−1} Σ_{t=1..min(D, m−p)} C(m−p−1, t−1)·(2^p − V(p, D−t)),
    Θ(m, k_lo, k_hi) = Σ_{t=2..m} Σ_{k = max(1, k_lo − (m − t))}^{min(k_hi, t)} (1 if k ∈ {1, t} else 2),
    Tr(m, r) = Σ_{e=1..r} Σ_{l=e−1..m−1} C(l, e−1)·2·(2·min(r − e, m − 1 − l) + 1),

and `Q(m, D')` is the number of gates of the query circuit `build_query(m, D')` of Appendix A, which feed its
outputs. This is a procedure-defined count. `costs.py` builds the circuit and counts it at every listed point; it is
the **only** procedure-defined count in this submission. All other quantities are exact closed forms. The scored
costs are `W = max_j (w·V_j + 2(m−1)) = w·V2 + 2(m−1)`, `S = w·2^{m−1}`, `C = m + w·V2`, `L = Q(m, D') + G_R` and
`P = w·2^{m−1} + w·Z(m, D)`, with error bounds `ε_c = ε_p = 0`.

The listed instances are `m = 23, 27, 31` (II.6). For the smallest instance, `m = 7`, we have `D = 4`, `D' = 3`,
`r1 = 1`, `r2 = 2` and `(V1, V2) = (8, 29)`.

## II.1 The scheme

**Index and coefficients.** The index `i ∈ [n0]` arrives as `⌈log₂ n0⌉` wires. Its low 15 bits are the copy number
`c = i mod w`, and the other bits are the rank `s = ⌊i/w⌋ ∈ [C(m, D')]`, since `C(m, D') = C(m, D)`. Both are
wiring. The rank names the `s`-th `D'`-subset `S'` of `[m]` in colex order: the unique `S' = {c_1 < … < c_{D'}}`
with `s = Σ_t C(c_t, t)`. Let `S = [m] \ S'`, so `|S| = D`. The map `s ↦ S` is a bijection onto the `D`-subsets of
`[m]`. For each copy `c` and each `D`-set `T`, put `a^c_T = x_{w·s(T) + c}`, where `s(T)` is the colex rank of
`[m] \ T`. Then

    f_c(y) = ⊕_{|T| = D} a^c_T · Π_{p∈T} y_p,     y ∈ {0,1}^m.

Since `f_c` is homogeneous of degree `D`, **`f_c(y) = 0` whenever `|y| < D`**.

**Stored structure (both servers identical).** Let `H = {y ∈ {0,1}^m : |y| ≥ τ}`, and for `y ∈ {0,1}^m` let
`ψ(y) ∈ {0,1}^{m−1}` be given by `ψ(y)_p = y_p ⊕ ¬y_{m−1}` (`p < m − 1`). For every `y ∈ H`, block number
`int(ψ(y))` holds the `w` bits `f_0(y), …, f_{w−1}(y)`, with bit `c` of the block equal to `f_c(y)`. So
`S_j = w·2^{m−1}`, and every block is one record.

**Lemma II.1 (layout).** (a) `ψ(¬y) = ψ(y)` for every `y`. (b) `ψ` restricted to `H` is a bijection onto
`{0,1}^{m−1}`. (c) For every `u ∈ {0,1}^m`, exactly one of `u`, `¬u` lies in `H`.
*Proof.* (a) `ψ(¬y)_p = ¬y_p ⊕ y_{m−1} = y_p ⊕ ¬y_{m−1}`. (c) `|u| + |¬u| = m = 2τ − 1`, so exactly one of them
has weight `≥ τ`. (b) The two sets `{y ∈ H : y_{m−1} = 1}` and `{y ∈ H : y_{m−1} = 0}` map to vectors of weight
`≥ τ − 1 = (m−1)/2` and `≤ (m − 1) − τ = (m−3)/2` respectively. The two images are disjoint, and on each part `ψ` is
injective (it keeps or complements the low `m−1` bits). By (c), `|H| = 2^{m−1}`, so the map is onto. ∎

For `u ∈ {0,1}^m` write `rep(u)` for whichever of `u`, `¬u` lies in `H`. **The block at address `int(ψ(u))` is
`F(u) = (f_c(rep(u)))_c`**, by Lemma II.1(a, b).

**Query.** The client draws `z` uniformly from `{0,1}^m` (`m` coins). It computes `v' = 1_{S'}` and
`q_2 = z ⊕ v'` with the circuit `build_query(m, D')` of Appendix A, and sends `q_1 = z` to server 1 and `q_2` to
server 2 (`C_q,j = m`). It keeps `v'`, `z`, `q_2` and `c`.

**Answer.** For each `E ∈ ball(m, r_j)`, in the fixed order, server `j` reads block `int(ψ(q_j ⊕ 1_E))` and sends
it. The answer is these `V_j` blocks in order (`C_a,j = w·V_j`).

**Reconstruction.** Put `p_1 = ¬z` and `p_2 = q_2`. Then `p_1 ⊕ p_2 = ¬v' = 1_S`. For server `j` and
`E ∈ ball(m, r_j)` the client computes the **mask**

    μ_{j,E} = [E ⊆ S] · [p_j ⊕ 1_E ∈ H].

It XORs, bitwise over the `w` positions, every received block `j, E` with `μ_{j,E} = 1`, and outputs bit `c` of the
result.

## II.2 Correctness

**Lemma II.2 (finite differences).** For every `p ∈ {0,1}^m`, every copy `c` and every `D`-set `S`,
`⊕_{U ⊆ S} f_c(p ⊕ 1_U) = a^c_S`.
*Proof.* By linearity it suffices to treat one monomial `g(y) = Π_{q∈T} y_q` with `|T| = D`. If some `q ∈ S \ T`,
pair each `U ⊆ S` with `U △ {q}`. The value of `g` does not depend on coordinate `q`, so the two terms cancel.
Otherwise `S ⊆ T`, and since `|S| = |T|`, `S = T`. The sum then factors as
`Π_{q∈S} ((p_q ⊕ 0) ⊕ (p_q ⊕ 1)) = 1`. ∎

**Lemma II.3 (what the client sums).** For server `j` and `E ∈ ball(m, r_j)`, the received block is
`F(p_j ⊕ 1_E)`, and `μ_{j,E} · F_c(p_j ⊕ 1_E) = [E ⊆ S] · f_c(p_j ⊕ 1_E)`.
*Proof.* Server 2 reads `ψ(q_2 ⊕ 1_E) = ψ(p_2 ⊕ 1_E)`. Server 1 reads `ψ(z ⊕ 1_E)`, and
`¬(z ⊕ 1_E) = ¬z ⊕ 1_E = p_1 ⊕ 1_E`, so by Lemma II.1(a) the address is `ψ(p_1 ⊕ 1_E)`. In both cases the block is
`F(u)` with `u = p_j ⊕ 1_E`. If `u ∈ H`, then `F_c(u) = f_c(u)` and the second factor of the mask is 1. If `u ∉ H`,
then `|u| < τ = D`, so `f_c(u) = 0`, and the second factor of the mask is 0. Both sides vanish. ∎

**Theorem (correctness).** The output is `x_i` for every database, index and coin string.
*Proof.* By Lemma II.3, bit `c` of the client's XOR is

    ⊕_{E ⊆ S, |E| ≤ r1} f_c(p_1 ⊕ 1_E)  ⊕  ⊕_{E ⊆ S, |E| ≤ r2} f_c(p_2 ⊕ 1_E).

Since `p_2 = p_1 ⊕ 1_S`, the second sum is over `f_c(p_1 ⊕ 1_{S\E})`. As `E` ranges over the subsets of `S` with
`|E| ≤ r2`, `U = S \ E` ranges over the subsets of `S` with `|U| ≥ D − r2 = r1 + 1`, each once. The first sum
covers the subsets `U = E` of `S` with `|U| ≤ r1`, each once. So the total is `⊕_{U ⊆ S} f_c(p_1 ⊕ 1_U) = a^c_S`
(Lemma II.2), and `a^c_S = x_{w·s + c} = x_i`. **Correctness is perfect.** ∎

## II.3 Privacy

Server `j`'s view is its structure, which is a fixed function of `x`, together with `q_j`. The blocks it reads and
its answer are deterministic functions of these two, and the servers use no coins. `q_1 = z` is uniform on
`{0,1}^m`. For every fixed `v'`, `q_2 = z ⊕ v'` is uniform too. So for every database and every two indices, each
server's view has the same distribution: **privacy is perfect.**

## II.4 Circuits and exact counts

A gate is any function of at most two input bits (cost 1); wires, fan-out and constants are free (rules §3).

### II.4.1 Preprocessing: `G_P,j = w·Z(m, D)`

Per copy, start from `F(y) = a_y` when `|y| = D` (an input wire) and `F(y) = 0` otherwise (a constant). For
`p = 0, …, m−1` in turn, and every `y` with `y_p = 1`, replace `F(y)` by `F(y) ⊕ F(y ⊕ e_p)`. This is the subset
zeta transform; at the end `F(y) = ⊕_{T ⊆ y, |T| = D} a_T = f(y)`. A step costs a gate exactly when both inputs
are non-constant; otherwise the XOR folds to a wire or a constant.

Before step `p`, `F(y)` is the XOR of `a_T` over the `D`-sets `T` that agree with `y` on coordinates `p, …, m−1`
and lie inside `y` below `p`. Write `t = |y ∩ {p, …, m−1}|` and `a = |y ∩ {0, …, p−1}|`. Then `F(y)` is
non-constant iff `t ≤ D` and `a ≥ D − t`; in particular every non-constant `F(y)` has `|y| = a + t ≥ D = τ`, so
`y ∈ H`. Step `p` combines `y` (with `y_p = 1` and upper weight `t ≥ 1`) and `y ⊕ e_p` (upper weight `t − 1`, same
lower part). Both are non-constant iff `t ≤ D` and `a ≥ D − t + 1`. Counting the upper parts (`y_p = 1` and `t − 1`
more of the `m − p − 1` coordinates above `p`) and the lower parts of weight at least `D − t + 1` gives `Z(m, D)`
gates per copy. The formula holds for every `D`, including `D > m/2`. Their input pairs are distinct, so no two
gates merge.

The stored values are the final `F(y)` for `y ∈ H`. Every gate feeds one of them: the value computed at `y` keeps
being XORed into `F(y)` until the end. The values for `y ∉ H` are the constant 0 and are not stored. The `w` copies
are independent, so `G_P,j = w·Z(m, D)` and `P_j = S_j + G_P,j`. Both servers run the same preprocessing.
`costs.py` checks `Z(m, D)` against this circuit, built with folding and merging, for `m = 7, 11`, and checks its
outputs against the definition of `f` on random coefficients.

### II.4.2 Answer: `G_A,j = 2(m−1)`, `R_j = B_j = V_j`, `U_j = w·V_j`

The circuit computes `t_p = q_{j,p} ⊕ q_{j,m−1}` (one XOR each) and `¬t_p` (one NOT each, feeding only read
addresses) for `p < m − 1`: `2(m − 1)` gates. The read for `E` has constant base 0, and its offset has bit `p`
equal to `¬t_p` if `[p ∈ E] = [m−1 ∈ E]` and to `t_p` otherwise. This equals
`(q ⊕ 1_E)_p ⊕ ¬(q ⊕ 1_E)_{m−1} = ψ(q_j ⊕ 1_E)_p`. Every `¬t_p` is used (by `E = ∅`), and every `t_p` is used (by
`E = {p}`, since `r_j ≥ 1`).

*Distinct addresses.* By Lemma II.1, `ψ(q ⊕ 1_{E1}) = ψ(q ⊕ 1_{E2})` iff `q ⊕ 1_{E1} ∈ {q ⊕ 1_{E2}, ¬(q ⊕ 1_{E2})}`,
i.e. iff `E1 = E2` or `E1 △ E2 = [m]`. The latter needs `|E1| + |E2| ≥ m`, but `|E1| + |E2| ≤ 2 r_j ≤ D < m`. So
the `V_j` reads address `V_j` distinct blocks on every execution: `B_j = R_j = V_j`, with no static duplicate.
Every bit of every block read is an answer output and there are no alignment gaps, so `U_j = w·V_j`. The answer
is the concatenation of the read outputs, which is wiring.

### II.4.3 Query: `G_Q = Q(m, D')`

`build_query(m, D')` of Appendix A, taken verbatim from the starter, outputs `v' = 1_{S'}` and `q_2 = z ⊕ v'`. Its
inputs are the rank `s` (`⌈log₂ C(m, D')⌉` wires) and the coins `z`. Its gate count `Q(m, D')` is
procedure-defined, and `costs.py` builds and counts it at every listed point. Appendix A states the construction,
its correctness proof, its small-case test, and the irredundancy certification at the listed instances.

### II.4.4 Reconstruction: `G_R`

Inputs: `v'`, `z`, `q_2` (client state, free wires), the 15 wires of `c`, and the two answers. All negations are
carried as literal polarities absorbed into the truth tables of the consuming gates (builder `LCircuit` in
`costs.py`), so the circuit contains **no NOT gate**.

1. **Predicates.** `π_∅ = 1`, `π_{{p}} = ¬v'_p` (a literal), and for `|E| ≥ 2`, `π_E = π_{E \ {max E}} ∧ ¬v'_{max E}`
   (one AND). Then `π_E = [E ∩ S' = ∅] = [E ⊆ S]`. The predicates for `|E| ≤ r2` are shared by both servers:
   `Σ_{s=2..r2} C(m, s)` gates.
2. **Thermometer (per server).** With the literals `u = p_j` (`u_p = ¬z_p` for server 1, `u_p = q_{2,p}` for server
   2), compute `g_{∅,k} = [|u| ≥ k]` for `k ∈ [τ − r_j, τ + r_j]` by the prefix recursion
   `T_{t+1,k} = T_{t,k} ∨ (T_{t,k−1} ∧ u_t)`. Here `T_{t,k} = 1` for `k ≤ 0` and `0` for `k > t`, and at prefix
   length `t` only the cells `max(1, k_lo − (m − t)) ≤ k ≤ min(k_hi, t)` are computed.
3. **Window tree (per server).** For `E ≠ ∅` with parent `P = E \ {l}`, `l = max E`, let
   `ρ(E) = min(r_j − |E|, m − 1 − l)` (and `ρ(∅) = r_j`). For `k ∈ [τ − ρ(E), τ + ρ(E)]`:

       g_{E,k} = (¬u_l ∧ g_{P,k−1}) ∨ g_{P,k+1}       (2 gates; the polarity of ¬u_l absorbed).

4. **Masks.** `μ_{j,∅} = g_{∅,τ}` (no gate), and `μ_{j,E} = π_E ∧ g_{E,τ}` for `E ≠ ∅` (one gate): `V_j − 1` gates
   per server.
5. **Accumulation.** AND each of the `w` bits of every received block with its mask: `w·(V1 + V2)` gates. XOR the
   `V1 + V2` masked blocks bitwise in a chain: `w·(V1 + V2 − 1)` gates.
6. **Selection.** Output bit `c` with a tree of `w − 1` two-way multiplexers `a ⊕ (sel ∧ (a ⊕ b))`, 3 gates each,
   on the 15 wires of `c`: `3(w − 1) = 98,301` gates.

**Lemma II.4 (thermometer).** `T_{t,k} = [Σ_{p<t} u_p ≥ k]`, and the thermometer has exactly
`Θ(m, τ − r_j, τ + r_j)` gates, all of which feed `g_{∅,·}`.
*Proof.* The recursion is the standard one: the prefix sum reaches `k` iff it already had `k`, or it had `k − 1`
and `u_t = 1`. Consider a cell `(t+1, k)`, i.e. prefix length `t + 1 ≥ 2` and `1 ≤ k ≤ t + 1`:
- if `k = 1`, then `T_{t,0} = 1` and the cell is `T_{t,1} ∨ u_t`, one gate;
- if `k = t + 1`, then `T_{t,t+1} = 0` and the cell is `T_{t,t} ∧ u_t`, one gate;
- otherwise it costs two gates.
At prefix length 1 the only cell is `T_{1,1} = u_0`, a literal with no gate. All computed `T_{t,k}` with
`1 ≤ k ≤ t`, `t ≥ 2` are non-constant gates with distinct input pairs, so nothing folds or merges. Every computed
cell `(t, k)` with `t < m` feeds the cell `(t+1, k)` (as its first operand) when that cell is computed, and
otherwise `k = max(1, k_lo − (m − t))` is below the range at `t + 1`. In that case `k < k_hi` (the range at `t` would
otherwise be a single value with `k_lo − (m − t) = k_hi`, impossible for `t < m` since `k_lo ≤ k_hi`), so the cell
`(t+1, k+1)` is computed and uses `(t, k)`. The cells at `t = m` are the outputs. So every gate feeds an output.
Summing the cell costs gives `Θ`. `costs.py` asserts `Θ = ` the built count for
every `m ≤ 40` and every window. ∎

**Lemma II.5 (window tree).** For every `E ∈ ball(m, r_j)` and every `k` in its window,
`g_{E,k} = [|u ⊕ 1_E| ≥ k]`. The tree has exactly `Tr(m, r_j)` gates, every one of which feeds a mask.
*Proof.* Function: adding `l ∉ E` changes the weight by `+1` if `u_l = 0` and by `−1` if `u_l = 1`. So the correct
value is `g_{P,k−1}` when `u_l = 0` and `g_{P,k+1}` when `u_l = 1`. Since `g_{P,k+1} ≤ g_{P,k−1}` (thermometer
monotonicity), the formula gives `g_{P,k−1} ∨ g_{P,k+1} = g_{P,k−1}` when `u_l = 0`, and `g_{P,k+1}` when `u_l = 1`.
Windows: a child `E ∪ {l'}` (with `l' > l`) has `ρ ≤ ρ(E) − 1`, so the `g_{E,k±1}` it needs lie in the window of
`E`. Count: a node with `|E| = e` and `max E = l` has `2(2ρ(E) + 1)` gates. There are `C(l, e−1)` such nodes, which
gives `Tr`. No folding or merging occurs: the parent window entries are non-constant gates, since `|u ⊕ 1_E|` takes
every value in `[0, m]` and the windows lie in `[1, m]` because `τ ± r_j ∈ [1, m]`; each AND has a distinct
`(¬u_l, g_{P,k−1})` pair; and each OR has a distinct pair. Used: `g_{E,τ}` feeds the mask of `E`. If `ρ(E) ≥ 1`,
the child `E ∪ {l+1}` exists with `ρ = ρ(E) − 1`, and its extreme entries `τ ± (ρ(E) − 1)` use `g_{E,τ±ρ(E)}`
(through `g_{P,k+1}` at the top and `g_{P,k−1}` at the bottom). More precisely, the child's entries
`k ∈ [τ − ρ(E) + 1, τ + ρ(E) − 1]` use `g_{E,k−1}` and `g_{E,k+1}`, which together cover every entry of the window of
`E` except possibly `τ`, and `g_{E,τ}` feeds the mask. By induction on `ρ(E)` (nodes with `ρ = 0` have only the entry
`τ`), every window gate feeds the output. The root window `[τ − r_j, τ + r_j]` is used by the child `{0}`, whose
`ρ = r_j − 1`, in the same way. ∎

**Lemma II.6 (masks and the count of `G_R`).** `μ_{j,E}` as built equals `[E ⊆ S]·[p_j ⊕ 1_E ∈ H]`, and the
reconstruction circuit has exactly the `G_R` of Theorem II.
*Proof.* `[p_j ⊕ 1_E ∈ H] = [|p_j ⊕ 1_E| ≥ τ] = g_{E,τ}` by Lemma II.5, and `π_E = [E ⊆ S]`. The count is the sum of
steps 1–6. No gate of one step merges with a gate of another: each step's gates have input pairs no other step uses.
The two servers' masks and trees have different inputs (`¬z` and `q_2`). The selection tree is `3(w − 1)` gates on
`w` distinct XOR chains. Every gate feeds the output: every mask feeds `w` AND gates of its block, the XOR chains
feed the selection tree, and every selection gate feeds the output. ∎

So the output equals the expression in the correctness proof, and `G_R` is exact. `costs.py` builds this circuit
(`build_fdh_reconstruct`) for `m = 7, 11` with `w ∈ {1, 2, 4}` and for `m = 15` with `w = 1`, and asserts that its
size equals the closed form `fdh_GR(m, w)`. It checks the masks exhaustively, over every rank and every `z`, for
`m = 7, 11`. It also runs the whole protocol end to end: preprocessing, the query circuit, both servers' `ψ` reads,
and this circuit. This is exhaustive over every `(s, z, c)` for `m = 7` with `w = 2`, and on pseudo-random `(s, z, c)`
for `m = 11` (`w = 2`) and `m = 15` (`w = 1`), always on 64 random databases at once.

## II.5 No padding (rules §5)

1. *Stored bits.* Every stored block `ψ(y)`, `y ∈ H`, is read and output on some execution (for example
   `q_j = y`, `E = ∅`), and every bit of a read block is an answer bit. There are no headers, junk or alignment
   gaps: `2^{m−1}` blocks of exactly `w` bits, and no stored value is a constant, since `f_c(y)` for `|y| ≥ D`
   contains `a^c_T` for every `D`-set `T ⊆ y`.
2. *Message bits.* Every query bit is used by the server's address circuit. Every answer bit (block `E`, position
   `c'`) feeds the output when `c = c'` and `μ_{j,E} = 1`, which happens for some index and coins (take `S ⊇ E`, and
   `z` with `p_j ⊕ 1_E ∈ H`). No query or answer bit equals another bit of the same message on every execution:
   query bits are independent uniform bits, and answer bits are values `f_c(y)` at distinct `(c, y)`.
3. *Gates and reads.* Reads are not static duplicates (II.4.2). The `2(m−1)` answer gates are needed. `¬t_p` is
   a NOT gate feeding only read addresses, which the rules exempt. Replacing `t_p = q_p ⊕ q_{m−1}` by any of
   `0, 1, q_p, ¬q_p, q_{m−1}, ¬q_{m−1}` changes bit `p` of the address of the read for `E = ∅` on some query. The
   server then reads a different stored block, which holds a different point `y ∈ H`, and its answer (the server's
   output) changes for some database. Each preprocessing gate is the only path from its two
   non-constant XOR operands to the stored value `F(y)` at that point of the transform, and replacing it by a
   constant, an operand or a negated operand changes the stored value for some database: each non-constant
   intermediate value is a XOR of a non-empty set of database bits, and the two operands are distinct such sets. The
   reconstruction gates are irredundant under the single-gate replacements of §5 kind 3. For a gate in steps 1–4,
   a replacement that changes some mask `μ_{j,E}` on some execution changes the output for a suitable database: the
   output changes by `F_c` at the affected point, a non-zero linear form in the database. The protected scanner
   `checkers/odc_scan.py` (both `full=False` and `full=True`), run on the predicate, thermometer, tree and mask
   circuit with outputs the masks of both servers and **all** valid inputs (every rank and every `z`), reports
   **zero** removable gates for `m = 7` (224 gates) and `m = 11` (1,601 gates). The scan is
   `python3 submission/certify.py masks M`. The construction is uniform in `m`.
   The gates of steps 5–6 are the AND/XOR/multiplexer structure of the starter's reconstruction, with every block
   masked. A replacement of an AND, XOR or multiplexer gate changes the output for the unit database at the
   affected position. The query circuit is certified separately (Appendix A).
4. *Static duplicate reads:* none (II.4.2).
5. *Error-only subcircuits:* none; the scheme is perfect.

## II.6 Listed FDH native points

| id | `m` | `D` | `D'` | `r1`, `r2` | `n0` | `S_j` | `V1`, `V2` | `Z(m, D)` | `G_A,j` | `G_Q` | `G_R` |
|---|---:|---:|---:|---|---:|---:|---:|---:|---:|---:|---:|
| `fdh23` | 23 | 12 | 11 | 5, 6 | `44,304,891,904` | `137,438,953,472` | `44,552`, `145,499` | `34,106,712` | `44` | `2,796` | `12,456,186,157` |
| `fdh27` | 27 | 14 | 13 | 6, 7 | `657,270,374,400` | `2,199,023,255,552` | `397,594`, `1,285,624` | `658,707,896` | `52` | `4,534` | `110,319,773,519` |
| `fdh31` | 31 | 16 | 15 | 7, 8 | `9,848,101,109,760` | `35,184,372,088,832` | `3,572,224`, `11,460,949` | `12,371,226,064` | `60` | `6,760` | `985,288,712,757` |

The terms of `G_R`, in the order of Theorem II: predicates; thermometers `Θ` for servers 1 and 2; trees `Tr` for
servers 1 and 2; masks for servers 1 and 2; accumulation; selection:

| id | `Σ C(m, s)` | `Θ` (1, 2) | `Tr` (1, 2) | masks (1, 2) | accumulation | selection | `G_R` |
|---|---:|---:|---:|---:|---:|---:|---:|
| `fdh23` | `145,475` | `434`, `456` | `132,694`, `469,180` | `44,551`, `145,498` | `12,455,149,568` | `98,301` | `12,456,186,157` |
| `fdh27` | `1,285,596` | `604`, `630` | `1,201,498`, `4,161,594` | `397,593`, `1,285,623` | `110,311,342,080` | `98,301` | `110,319,773,519` |
| `fdh31` | `11,460,917` | `802`, `832` | `10,915,014`, `37,210,760` | `3,572,223`, `11,460,948` | `985,213,992,960` | `98,301` | `985,288,712,757` |

Per-server quantities (`B_j = R_j`; the last column is `w·R_j + G_A,j`):

| id | `j` | `S_j` | `R_j` | `U_j` | `G_A,j` | `G_P,j` | `C_q,j` | `C_a,j` | `w·R_j + G_A,j` |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `fdh23` | 1 | `137,438,953,472` | `44,552` | `1,459,879,936` | `44` | `1,117,608,738,816` | `23` | `1,459,879,936` | `1,459,879,980` |
| `fdh23` | 2 | `137,438,953,472` | `145,499` | `4,767,711,232` | `44` | `1,117,608,738,816` | `23` | `4,767,711,232` | `4,767,711,276` |
| `fdh27` | 1 | `2,199,023,255,552` | `397,594` | `13,028,360,192` | `52` | `21,584,540,336,128` | `27` | `13,028,360,192` | `13,028,360,244` |
| `fdh27` | 2 | `2,199,023,255,552` | `1,285,624` | `42,127,327,232` | `52` | `21,584,540,336,128` | `27` | `42,127,327,232` | `42,127,327,284` |
| `fdh31` | 1 | `35,184,372,088,832` | `3,572,224` | `117,054,636,032` | `60` | `405,380,335,665,152` | `31` | `117,054,636,032` | `117,054,636,092` |
| `fdh31` | 2 | `35,184,372,088,832` | `11,460,949` | `375,552,376,832` | `60` | `405,380,335,665,152` | `31` | `375,552,376,832` | `375,552,376,892` |

---

# Part III. Nominations and candidates at `n = 10^13`

The native points are `fdh23`, `fdh27` and `fdh31` (Theorem II), plus the four split points of I.4 (Theorem I).
Each nomination `(X, a, Y, b)` uses one split point `Y` with `b = 1` and `a·n0_X + n0_Y = n` exactly. Both parts
are perfect, so `ε_p,X + ε_p,Y = 0 ≤ 2^{−128}` (rules §5.3).

| nomination `(X, a, Y, b)` | `a·n0_X` | `n0_Y` |
|---|---:|---:|
| `(fdh31, 1, split_151898890240, 1)` | `9,848,101,109,760` | `151,898,890,240` |
| `(fdh27, 8, split_4741837004800, 1)` | `5,258,162,995,200` | `4,741,837,004,800` |
| `(fdh23, 52, split_7696145620992, 1)` | `2,303,854,379,008` | `7,696,145,620,992` |
| `(fdh23, 43, split_8094889648128, 1)` | `1,905,110,351,872` | `8,094,889,648,128` |

The client cost of each sum, by rules §5.3, is `L = G_Q,X + G_Q,Y + D(n, n_X) + E(n, a·n_X) + D(n, n_Y) +
Sel(X, a) + Sel(Y, 1) + 3`. Its terms are:

| sum | `G_Q,X` | `G_Q,Y` | `D(n, n_X)` | `E(n, a·n_X)` | `D(n, n_Y)` | `Sel(X, a)` | `Sel(Y, 1)` | `L` |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| `1×fdh31 + split_151898890240` | `6,760` | `0` | `84` | `57` | `511` | `985,288,712,757` | `303,798,885,919` | `1,289,087,606,091` |
| `8×fdh27 + split_4741837004800` | `4,534` | `0` | `335` | `47` | `176` | `882,558,188,173` | `9,483,680,469,355` | `10,366,238,662,623` |
| `52×fdh23 + split_7696145620992` | `2,796` | `0` | `522` | `51` | `175` | `647,721,680,317` | `15,392,299,110,463` | `16,040,020,794,327` |
| `43×fdh23 + split_8094889648128` | `2,796` | `0` | `522` | `55` | `174` | `535,616,004,877` | `16,189,787,354,871` | `16,725,403,363,298` |

The resulting candidates are in the Summary table. The headline is `1×fdh31 + split_151898890240`, with `(W, S, C, L, P) =
(451,501,850,684; 35,260,321,533,952; 451,501,821,983; 1,289,087,606,091; 440,640,657,199,104)`. The checks in `submission.json` give the protected `depir_point`
checker exactly this payload, and it returns these values. For information, the copies conversions of the native
points (rules §5.2), which the board also derives, are:

| candidate | `W` | `S` | `C` | `L` | `P` |
|---|---:|---:|---:|---:|---:|
| `fdh23` copies (`k = 226`) | `1,077,502,748,376` | `31,061,203,484,672` | `1,077,502,738,455` | `2,815,098,075,475` | `283,640,778,457,088` |
| `fdh27` copies (`k = 16`) | `674,037,236,544` | `35,184,372,088,832` | `674,037,235,739` | `1,765,116,381,218` | `380,537,017,466,880` |
| `fdh31` copies (`k = 2`) | `751,104,753,784` | `70,368,744,177,664` | `751,104,753,695` | `1,970,577,432,361` | `881,129,415,507,968` |

# Part IV. The cost script

`costs.py` is standard-library Python with exact integers and is deterministic.

* **Part A** (Appendix A) contains the starter's `Circuit`, `build_unrank`, `build_query`, `Q`, `V`, `Z`,
  `check_unrank_invariant`, `branch_coverage_report` and its small-case test, renamed `query_small_case_test`. The
  construction code is verbatim. Three things changed: the target list is now
  `QPARAMS = [(23, 11), (27, 13), (31, 15)]` (the starter's `PARAMS` is not used), the supplementary list is now
  `REGIME_CASES = QPARAMS`, and some comments and docstrings were adapted.
* **Part B** contains Theorem I: `split_GR` (the closed form), `build_split_reconstruct` (used by tests only) and
  `split_small_case_test`.
* **Part C** contains Theorem II: `fdh_point`, and `fdh_GR` with `therm_closed` (`Θ`) and `tree_count` (`Tr`). It
  also has the builders `build_therm` and `build_fdh_reconstruct`, used by the tests. The tests are
  `fdh_check_layout` (Lemma II.1, addresses, distinct reads), `fdh_check_preprocess` (`Z`), the size checks,
  `fdh_check_masks`, `fdh_check_end_to_end`, and the checks of `Θ` and `Tr` against built or enumerated counts.
* **Part D** lists the native points and nominations. `{"mode": "size", "k": 13}` prints them as cdp1
  decimal-string points, under `pts` and `noms`.
* `{"mode": "small_case_test", "k": 13}` runs all tests (Part A, then B, then C) in about 40 s using under 50 MB.

# Part V. Relation to published work

* **Finite differences.** The two-server scheme with evaluations on the Boolean cube, and with the two servers
  covering the low and high halves of the subsets of `S`, is Henzinger and Ragavan, *Two-Server Private Information
  Retrieval in Sublinear Time and Quasilinear Space* (EUROCRYPT 2026; ePrint 2025/2008). The challenge's starter
  submission implements it with odd `D ≤ m/2`, full truth-table storage, and `w` copies per block.
* **What is new here.**
  1. *Half storage:* with odd `m` and `D = (m+1)/2`, the polynomial vanishes below weight `D`, so only the `2^{m−1}`
     points of weight `≥ D` are stored. The address `ψ` identifies each point with its complement (Lemma II.1). The
     server's address circuit stays at `2(m − 1)` gates, and the client discards a block whose point falls in the
     unstored half with a thermometer/window-tree mask. This halves `S` and `P` at a given `(m, D)`, and makes
     `D > m/2` with `S/n0` near 3.5 available.
  2. *Even degree with asymmetric balls* (`r1 = D/2 − 1`, `r2 = D/2`).
  3. *Complement unranking:* the starter's proven query circuit is reused unchanged on `S' = [m] \ S`, of odd size
     `D'`. The server's identity `ψ(¬y) = ψ(y)` absorbs the complement, so server 1 can be sent `z` itself.
  4. The split-download native points, and direct sums mixing the two, for the storage budgets `σ = 1, 1.1, 2, 4`.
* Split download and the storage-access circuit: Chor–Goldreich–Kushilevitz–Sudan (trivial PIR), and Klein and
  Paterson (1980) for the `2N + O(√N)` multiplexer.

---

# Appendix A. The query circuit `build_query(m, D')` (reproduced from the starter submission)

The text below is the starter's proof of its query circuit (its §4.3), reproduced verbatim. **In this appendix, `D`
denotes this submission's `D' = (m − 1)/2`, `S` denotes `S'`, and `v` denotes `v'`.** The starter's hypotheses are
"odd `D` with `3 ≤ D ≤ m/2`", and `D' = (m−1)/2` satisfies them for every `m ≡ 3 (mod 4)`, `m ≥ 7`. Where the text
mentions `costs.small_case_test()`, the same code is `query_small_case_test()` here, and it is called by
`small_case_test()`.


The circuit takes the rank `s` (`b = ⌈log₂ C(m, D)⌉` wires) and outputs `v = 1_S` and `q_2 = z ⊕ v`.

- **Unranking (uniform structural construction for all `(m, D)`).** Keep physical state flags `τ_1, …, τ_D`
  only for the non-zero remaining counts `t ∈ {1, …, D}` (initially `τ_D = 1`; the absorbing done state `t = 0`
  emits no gate and is tracked only at compile time) and a residual bus `s` on `b = ⌈log₂ C(m, D)⌉` wires.
  All internal wires are tracked as signed literals `(wire, polarity)` so every internal negation is absorbed into
  the 4-bit truth table of its consuming two-input gate (and outputs `v_p` are emitted non-negated, producing zero
  absorbable standalone NOT gates). At compile time the builder maintains, for each reachable *true* remaining
  count `t* ∈ {0, 1, …, D}`:
  - a union `I_{t*}` of closed integer intervals (merged via `merge_iv_c`, collapsing to the enclosing hull
    `[(res[0][0], res[-1][1])]` whenever `len(res) > IV_CAP = 8`, i.e., at least nine disjoint merged intervals;
    block splits via `split_blocks_c` over `width`-bit blocks collapse soundly to the enclosing block hull
    `[(k << width, ((ke + 1) << width) - 1)]` whenever the first and last block indices `k = a >> width`,
    `ke = b >> width` satisfy `ke − k > BLOCK_CAP = 4`, i.e., at least six blocks),
  - a set `P_{t*}` of bit indices `j` where a Rule-4b shift `+2^j` may currently be pending, and
  - an optional flag `msb_only[t*] = (w_{t*} − 1, C(p, t*))` recording when `t*` was entered solely via a 1-step
    Rule-4b shift that placed `[r* ≥ C(p, t*)]` directly on wire `s_{w_{t*} − 1}`.

  At each step `p = m − 1` down to `0`, the builder executes five uniform structural rules:
  - **Per-step bus trim.** Truncate `s` to `b_p = ⌈log₂ max_{t ∈ T} C(p + 1, t)⌉` wires (`0` if the maximum is `1`),
    and replace each `I_{t*}` (`t* ∈ {0} ∪ T`) by `I_{t*} mod 2^{b_p}`.
  - **Per-state comparison and Rule 3 (cap-prefix carry folding).** For each active `t ∈ T` (`t ≥ 1`):
    - If `C(p, t) = 0` (`p < t`), set `ι_t = τ_t`.
    - If `C(p, t) ≥ C(p + 1, t)`, element `p` is never taken at state `t`.
    - Otherwise let `w_t = min(b_p, ⌈log₂ C(p + 1, t)⌉)` and `r_t = ⌈log₂ C(p, t − 1)⌉` (`0` if `C(p, t − 1) ≤ 1`),
      and form the ripple carry chain of `s[:w_t] + (2^{w_t + 1} − C(p, t))`: `c_0 = 0`, `c_{j+1} = s_j ∨ c_j` if
      `k_j = 1` else `s_j ∧ c_j`, where `k_j` is bit `j` of `2^{w_t + 1} − C(p, t)`.
      - *Rule 3 (cap-prefix carry folding):* For `j ≥ r_t`, `c_{j+1}` feeds only `c_{w_t}`. If
        `msb_only[t] = (w_t − 1, C(p, t))`, omit all carry gates for `j ≥ r_t` and set `c_{w_t} = s_{w_t − 1}`.
        Otherwise, whenever `j ≥ r_t`, `P_t = ∅` (no pending Rule-4b shift), `k_j = 1`, bit `j` of `C(p, t)` is `0`,
        and `(C(p, t) & ¬(2^{j+1} − 1)) | 2^j ≥ C(p + 1, t)`, omit the OR gate (`c_{j+1} = c_j`) and set bit `j` in
        `M_skip`.
  - **Rule 5 (sound guard omission and `p ≤ 4` stay folding).**
    - *State-guard omission:* Set `ι_t = c_{w_t}` (omitting `τ_t`) iff for every other reachable true state
      `t' ∈ dom(I) \ {t}` (explicitly including `t' = 0` whenever `0 ∈ dom(I)`), either:
      (a) `max_{x ∈ I_{t'} mod 2^{w_t}} (x & ¬M_skip) < C(p, t)` (or `max(I_{t'} mod 2^{w_t}) < 2^{w_t − 1}` when
          `msb_only[t]` holds), or
      (b) `t = 1`, `t' ≥ 1`, and either `C(p, t') = 0` or (`C(p, t') ≤ C(p, 1)` and `w_{t'} ≥ w_1`).
      Otherwise set `ι_t = τ_t ∧ c_{w_t}`.
    - *Membership and state update:* Set `v_p = ∨_{t ∈ T} ι_t`. Update each `t ∈ {1, …, D}` reachable at `p − 1` by
      `τ'_t = stay_t ∨ ι_{t+1}` where normally `stay_t = τ_t ∧ ¬ι_t` (no `τ_0` wire is built). When `t = 1`,
      `0 ∉ dom(I)`, and `p ≤ 4` (which, since `D ≥ 3` is odd and `m ≥ 2D ⇒ m − D ≥ D`, holds iff
      `(m, D) ∈ {(6, 3), (7, 3)}` at `p = m − D`), set `stay_1 = ¬ι_1` and mark `r5b_fired = True` (omitting `∨ ι_2`
      when `ι_1` was guarded by `τ_1`, and omitting `∨ ι_2` at `p = 1` whenever `r5b_fired = True`).
  - **Rules 1, 2, and 4 (carry-delta residual update).** Truncate `s` to `b_{p−1} = ⌈log₂ max_{t ∈ T'} C(p, t)⌉`.
    - *Rule 1 (skip `t = 1`):* State `t = 1` transitions to `t* = 0`, which never reads `s` again; emit zero
      residual-update gates for `t = 1`.
    - *Rule 2 (no high-bit clearing):* For each `t ≥ 2` with a comparison above, update only bits
      `j < min(b_{p−1}, w_t, r_t)`.
    - *Rule 4 (multi-step carry-delta / MSB observability folding):* Normally bit `j < r_t` updates as
      `s_j ← s_j ⊕ (ι_t ∧ (c_j ⊕ k_j))` (one gate for `ι_t ∧ ¬c_j` when `k_j = 1`). Rule 4b is eligible at
      `(p, t, j)` only when every pending shift `j_1 ∈ P_t` satisfies either `(j_1 ≥ r_t ∧ j < j_1)` (the old shift
      `j_1` is strictly above bit `j` and dropped by the `r_t`-bit window at the end of step `p`) or
      `(j_1 = j ∧ k_j = 1)` (same bit `j` with `flip_j = 0`, which preserves the single `+2^j` shift without
      stacking). When eligible, `c_j ≠ 0`, and `low = C(p, t) mod 2^j > 0`, let
      `s_min = (C(p, t) & ¬(2^j − 1)) + 2^j`. (Note `j < r_t ⇒ 2^j < C(p, t − 1)`, so `s_min < C(p + 1, t)` always;
      and for any `j ≤ r_t − 2`, `s_min + 2^j < C(p, t) + 2^{j+1} ≤ C(p, t) + 2^{r_t − 1} < C(p, t) + C(p, t − 1) =
      C(p + 1, t)`, so ONLY `j = r_t − 1` can ever satisfy `s_min + 2^j ≥ C(p + 1, t)` — which together with the
      eligibility guard structurally enforces `|P_t| ≤ 1` for all `(m, D)`.) When `s_min + 2^j ≥ C(p + 1, t)`,
      `c_j = 0` occurs on `[C(p, t), C(p + 1, t))` only on the single block `[s_min, min(C(p + 1, t) − 1, s_min + low − 1)]`,
      whose true residual `y = s − C(p, t)` lies in `[y_min, y_max]` with `y_min = s_min − C(p, t)` and
      `y_max = min(C(p + 1, t) − 1, s_min + low − 1) − C(p, t)`. Require `y_max < 2^j` and test the forced-take chain
      `(p − k, t − k)` for `k = 1, 2, …` (updating `y_min ← y_min − C(p − k, t − k)`, `y_max ← y_max − C(p − k, t − k)`
      after each step): if at every step `y_min ≥ C(p − k, t − k)` and `y_max < 2^j` until `t − k = 1` or
      `⌈log₂ C(p − k, t − k − 1)⌉ ≤ j` (bit `j` dropped), replace `ι_t ∧ (c_j ⊕ k_j)` with `ι_t` when `k_j = 0`
      (`s_j ← s_j ⊕ ι_t`, 1 gate) and with `0` when `k_j = 1` (0 gates).
- **Whole-range simulation invariant and proof of correctness for all odd `D` (`3 ≤ D ≤ m/2`).**
  For any valid input rank `s_0 ∈ [0, C(m, D))`, let `S ⊆ [m]` be the `s_0`-th `D`-subset in colex order, and at the
  start of step `p` let `(t*, r*)` be the *exact mathematical greedy state*: `t* = |S ∩ {0, …, p}| ∈ {0, …, D}` and
  `r* = Σ_{u=1..t*} C(c_u, u) ∈ [0, C(p + 1, t*))`. Let `s_bus = int(s[:b_p])` be the integer on the physical bus.
  We prove by downward induction on `p = m − 1, …, 0` that every valid input satisfies:
  - **(I1 — State flags):** For every `t ∈ T` with `t ≥ 2`, `τ_t = [t* = t]`. For `1 ∈ T`: if `r5b_fired = False`
    (which holds at every step for all `(m, D) ∉ {(6, 3), (7, 3)}`, and for `p ≥ m − D` on `(6, 3)` and `(7, 3)`),
    `τ_1 = [t* = 1]`; if `r5b_fired = True` (which occurs only for `(m, D) ∈ {(6, 3), (7, 3)}` at steps `p < m − D`,
    i.e., `p ≤ 3`), `τ_1 = 1` when `t* = 1`, `τ_1 = 0` when `t* = 0`, and when `t* ≥ 2`, `τ_1 ∈ {0, 1}` with
    `τ_1 = 1` guaranteed whenever `r* < p`.
  - **(I2 — Residual and pending shift):** If `t* ≥ 1`, then `s_bus mod 2^{w_{t*}} = r* + δ`, where either `δ = 0`,
    or `δ = 2^j` with `j ∈ P_{t*}`, `j < w_{t*}`, and `(p, t*, r*, j)` satisfies the forced-take chain contract
    (`C(p − k, t* − k) ≤ r*_k < 2^j` until `t* − k = 1` or `r_{t* − k} ≤ j`). Moreover, if
    `msb_only[t*] = (w_{t*} − 1, C(p, t*))`, then `s_{w_{t*} − 1} = [r* ≥ C(p, t*)]`.
  - **(I3 — Sound true-state bus inclusion):** `t* ∈ dom(I)` and `s_bus ∈ I_{t*}` (indexed by the *true* state `t*`,
    never by a spurious flag).

  *Proof of induction.*
  - *Base (`p = m − 1`):* `t* = D`, `r* = s_0 ∈ [0, C(m, D))`, `τ_D = 1`, `s_bus = s_0 ∈ I_D = {[0, C(m, D) − 1]}`,
    `δ = 0`, `P_D = ∅`, `r5b_fired = False`. Thus (I1)–(I3) hold.
  - *Step `p` comparisons:* If `t* ≥ 1`, `c_{w_{t*}} = [r* ≥ C(p, t*)]`: when `msb_only[t*]` holds this is (I2);
    when `δ = 0`, `r* < C(p + 1, t*)` so every Rule-3 skipped bit `j ≥ r_{t*}` has `r*_j = 0` on the boundary prefix
    above `j`, leaving `c_{w_{t*}}` exact; when `δ = 2^j` (`P_{t*} ≠ ∅`), Rule 3 is disabled (`M_skip = 0`) and (I2)
    guarantees `C(p, t*) ≤ r* < 2^j`, so `s_lo = r* + 2^j ≥ r* ≥ C(p, t*)` (giving `c_{w_{t*}} = 1`) and agrees with
    `r*` on all bits `< j` (giving identical carries `c_0, …, c_{j−1}` and identical low-`j` difference bits).
  - *Step `p` guard omission:* For every active `t ≠ t*`, (I3) ensures `s_bus ∈ I_{t*}`. Under clause (a),
    `s_bus mod 2^{w_t} ∈ I_{t*} mod 2^{w_t}` has masked value `< C(p, t)` (or `< 2^{w_t − 1}` under `msb_only[t]`),
    forcing `c_{w_t} = 0` and hence `ι_t = 0 = τ_t ∧ c_{w_t}`. Under clause (b) (`t = 1`, `t* ≥ 1`), whenever
    `c_{w_1} = 1` we have `s_bus mod 2^{w_{t*}} ≥ s_bus mod 2^{w_1} ≥ C(p, 1) ≥ C(p, t*)`, so `ι_{t*} = 1` already
    sets `v_p = 1`; `t = 1` does not modify `s` (Rule 1), no `τ_0` wire exists, and `stay_1 = τ_1 ∧ ¬ι_1` is still
    `0` when `τ_1 = 0` (while if `r5b_fired`, `p ≤ 3` and `C(q, t') ≤ C(q, 1) = q` for every `q ≤ 3, t' ≥ 2`, so any
    `τ_1 = 1` during `t* ≥ 2` can fire `ι_1 = 1` only when `ι_{t*} = 1` already fires). Thus `v_p = [t* ≥ 1 ∧ r* ≥ C(p, t*)] = [p ∈ S]`,
    and for every `t ≥ 2`, `ι_t = [t* = t ∧ r* ≥ C(p, t)]` is exact!
  - *Preservation to `p − 1`:*
    - *(I1):* Exactness of `ι_t` for `t ≥ 2` immediately yields `τ'_t = [t*' = t]` for all `t ≥ 2`. For `t = 1`,
      when `r5b_fired = False` and Rule 5b does not fire, `ι_1` is `1` on `t* = 1` iff `r* ≥ C(p, 1)` and `τ_1 = 0`
      on `t* ≠ 1`, so `τ'_1 = [t*' = 1]`.
      - When Rule 5b fires (`0 ∉ dom(I)`, `p ≤ 4`, i.e., `(m, D) ∈ {(6, 3), (7, 3)}` at `p = m − D`), `stay_1 = ¬ι_1`
        yields `τ'_1 = 1` on `t*' = 1` (`t* = 1, ι_1 = 0` or `t* = 2, ι_2 = 1`), `τ'_1 = 0` on `t*' = 0` (`t* = 1,
        ι_1 = 1, ι_2 = 0`), and on `t*' ≥ 2`: if `ι_1` is guarded (`(7, 3)` at `p = 4`), `t* ≥ 2 ⇒ τ_1 = 0 ⇒ ι_1 = 0
        ⇒ stay_1 = ¬ι_1 = 1` (which also makes `∨ ι_2` redundant since `ι_2 = 1 ⇒ t* = 2 ⇒ stay_1 = 1`); if `ι_1` is
        unguarded (`(6, 3)` at `p = 3`), any `t*' ≥ 2` with `r*' < p − 1 = 2` had either `t* = t*' ≥ 2, r* = r*' < 2 < 3 = C(3, 1)`
        or `t* = 3, r* = r*' + C(3, 3) = r*' + 1 < 3 = C(3, 1)`, so in both cases `s_bus mod 2^{w_1} = r* < 3` (since
        `δ = 0` at `p = 3` on `(6, 3)`), giving `ι_1 = 0` and hence `τ'_1 = stay_1 = 1`.
      - At subsequent steps `p ≤ 3` with `r5b_fired = True` (i.e., `p ∈ {2, 1}` on `(6, 3)` and `p ∈ {3, 2, 1}` on
        `(7, 3)`), whenever `t*' ≥ 2` and `r*' < p − 1`: either `t* = t*' ≥ 2` stayed with `r* = r*' < p − 1 < p`
        (so by the induction hypothesis `τ_1 = 1`, and `s_bus mod 2^{w_1} = r* < p = C(p, 1)` gives `ι_1 = 0`), or
        `t* = t*' + 1 ≥ 3` took `p` (`C(p, t*) = 1` on `p = 3, t* = 3`, the only reachable case) with
        `r* = r*' + 1 < (p − 1) + 1 = p` (so again by the induction hypothesis `τ_1 = 1` and `ι_1 = 0`), yielding
        `τ'_1 = stay_1 = τ_1 ∧ ¬ι_1 = 1`. In particular, at `p = 1`, `t* = 2` implies `r* ∈ [0, C(2, 2)) = {0}`, so
        `r* = 0 < 1 = p` gives `τ_1 = 1` by (I1), and by (I2) the bus LSB satisfies `s_bus[0] = (r* + δ) mod 2 = 0`
        (since `C(1, 2) = 0` and `w_2 = 0`, no shift is active at `p = 1`), giving `ι_1 = τ_1 ∧ s_bus[0] = 0` and
        hence `stay_1 = τ_1 ∧ ¬ι_1 = 1`, making `∨ ι_2` redundant (`stay_1 ∨ ι_2 = stay_1`). (Both `(6, 3)` and `(7, 3)`
        are also verified exhaustively over all ranks and masks, and mechanically for the strengthened (I1), inside
        `costs.small_case_test()`.)
    - *(I2):* Only `ι_{t*}` (when `t* ≥ 2`) can fire among `t ≥ 2`, so `s` is unchanged on `t* ≤ 1` or on non-takes
      (`r* < C(p, t*)`, which by (I2) forces `δ = 0`). When `t* ≥ 2` takes `p`, bits `j < r_{t*}` receive
      `((r* + δ) − C(p, t*)) mod 2^{r_{t*}}` plus `+2^j` if Rule 4b folds bit `j` on `c_j = 0`; any shift bit `≥ r_{t*}`
      is dropped by the `r_{t*}`-bit window, any shift bit `< r_{t*}` is recorded in `P'_{t* − 1}` and continues the
      verified forced-take chain, and if `t*' = t* − 1` is entered exclusively via `j = r_{t*} − 1` with `P_{t*} = ∅`
      and `s_min − C(p, t*) = C(p − 1, t*')`, every `r*' ≥ C(p − 1, t*')` has `s'_{r_{t*} − 1} = 1` and every
      `r*' < C(p − 1, t*')` has `s'_{r_{t*} − 1} = 0`, establishing `msb_only[t*']`.
    - *(I3):* Each true transition into `t*'` is soundly mapped into `I'_{t*'}`: `t* = 0` stays or receives
      `t* = 1` taking `p` (`s_bus mod 2^{w_1} = p`); `t* = t` staying has `δ = 0` and `s_bus mod 2^{w_t} < C(p, t)`;
      `t* = t + 1` taking `p` has `s_bus mod 2^{w_{t+1}} ∈ [C(p, t + 1), C(p + 1, t + 1) − 1]` (or up to
      `2^{w_{t+1}} − 1` when `P_{t+1} ≠ ∅`), subtracts `C(p, t + 1)` mod `2^{r_{t+1}}` while preserving bits `≥ r_{t+1}`,
      and includes `+2^{sj}` for every `sj ∈ P'_{t*'}`. Because `split_blocks_c` (enclosing block hull whenever
      first and last block indices `k, ke` satisfy `ke − k > 4`, i.e., at least six blocks) and `merge_iv_c`
      (enclosing hull whenever `len(res) > 8`, i.e., at least nine disjoint merged intervals) are monotone
      over-approximations and step `p − 1` reduces mod `2^{b_{p−1}}`, `s'_bus ∈ I'_{t*'}` holds universally. ∎
- **Query.** `q_2 = z ⊕ v`, one XOR (or XNOR if a primary output `v_p` is emitted as a negated wire) per coordinate.

The gate builder (`Circuit.gate`) folds constant inputs, single-argument truth tables, equal inputs `f(x, x)`, and
complementary inputs `f(x, ¬x)` / `f(¬x, x)` to the resulting constant, wire, or NOT (cancelling double negations
`¬(¬x) = x`), canonicalizes argument order, and merges identical gates. `Q(m, D)` is the number of gates that feed an
output, and `costs.py` computes it by building this circuit (`build_query`) via one uniform code path at every `(m, D)`.
The construction is deterministic, so `Q` is a fixed integer for each `(m, D)`; it is a procedure-defined count
(rules §3, §8).

**Restricted-ODC certification at this submission's instances.** Running the protected scanner
`checkers/odc_scan.py` (`scan_circuit_odc`, `full=False`: replacements `{0, 1, a, ¬a, b, ¬b}` plus absorbable
NOTs, all outputs `v` and `q_2`, coins `z` handled exactly) on a subset of valid ranks proves irredundancy on the
whole domain whenever it reports zero removable gates. A gate that is not replaceable on the subset is not
replaceable on all ranks. Results:

* `(23, 11)`: 60,000 ranks (the first and last 4,096, the colex boundary ranks around every `C(p, t)` prefix, and
  seeded random ranks). Zero removable gates, zero absorbable NOTs.
* `(27, 13)`: the same 60,000-rank construction alone left two gates unresolved. A direct bit-sliced search over all
  ranks found the witness rank 10,399,200 for both, and the scan over the 60,000 ranks plus this rank reports zero
  removable gates.
* `(31, 15)`: the 60,000-rank construction alone left one gate unresolved. Its witness rank is 300,527,158, and the
  scan over the 60,000 ranks plus this rank reports zero removable gates.

The scan script, with its rank-selection rule (`query_ranks`), is `certify.py` in this submission:
`python3 submission/certify.py query M` from the repository root. It runs outside the 120 s sandbox (`(23, 11)`: 60,000 ranks, about 25 s and 91 MB, `(27, 13)`: 60,001 ranks, about 57 s and 162 MB, `(31, 15)`: 60,001 ranks, about 119 s and 288 MB).
For each instance it prints `CERTIFIED` (zero removable gates, zero absorbable NOTs).

**Exact `Q(m, D')` values at this submission's instances:**

| `(m, D')` | `C(m, D')` ranks | `Q(m, D')` |
|---|---:|---:|
| `(23, 11)` | `1,352,078` | `2,796` |
| `(27, 13)` | `20,058,300` | `4,534` |
| `(31, 15)` | `300,540,195` | `6,760` |

**Small-case test and branch coverage.** `query_small_case_test()` runs the starter's exhaustive test on the 10
`SMALL_CASES` `(6,3), (7,3), (8,3), (9,3), (10,3), (10,5), (11,3), (11,5), (14,7), (15,3)`. It checks every rank and
every mask `z`, and mechanically checks the invariant (I1)–(I3) at every step. It asserts with
`branch_coverage_report(SMALL_CASES, QPARAMS)` that every rule-level construction branch fired by the listed
instances `QPARAMS` is also fired by the exhaustive cases. It then runs the supplementary functional checks on
`REGIME_CASES = QPARAMS`. Per-branch firings:

| branch | firings in `SMALL_CASES` | firings in `QPARAMS` | exhaustive cases firing it |
|---|---:|---:|---|
| `block_hull_collapse` | 8 | 100 | `(15,3)`×8 |
| `carry_kb0` | 523 | 3,251 | `(6,3)`×8, `(7,3)`×16, `(8,3)`×22 … |
| `carry_kb1` | 536 | 3,058 | `(6,3)`×15, `(7,3)`×22, `(8,3)`×29 … |
| `const_zero` | 38 | 39 | `(6,3)`×3, `(7,3)`×3, `(8,3)`×3 … |
| `iv_hull_collapse` | 1 | 4 | `(15,3)`×1 |
| `rule1_skip_t1` | 63 | 42 | `(6,3)`×3, `(7,3)`×4, `(8,3)`×5 … |
| `rule2_trim_rem_w` | 176 | 512 | `(6,3)`×6, `(7,3)`×8, `(8,3)`×10 … |
| `rule3_cap_prefix_skip` | 18 | 40 | `(8,3)`×1, `(9,3)`×1, `(10,3)`×1 … |
| `rule3_only_msb_ge` | 1 | 0 | `(6,3)`×1 |
| `rule4_normal_kb0` | 346 | 2,933 | `(6,3)`×5, `(7,3)`×8, `(8,3)`×11 … |
| `rule4_normal_kb1` | 335 | 2,593 | `(6,3)`×7, `(7,3)`×11, `(8,3)`×16 … |
| `rule4b_1step_kb0` | 13 | 53 | `(6,3)`×1, `(7,3)`×1, `(8,3)`×1 … |
| `rule4b_1step_kb1` | 15 | 41 | `(6,3)`×1, `(7,3)`×1, `(8,3)`×1 … |
| `rule4b_multistep_kb1` | 2 | 28 | `(14,7)`×2 |
| `rule4b_pend_skip` | 4 | 112 | `(14,7)`×4 |
| `rule5_guarded` | 222 | 551 | `(6,3)`×7, `(7,3)`×10, `(8,3)`×13 … |
| `rule5_t1_dom` | 12 | 0 | `(6,3)`×2, `(7,3)`×2, `(8,3)`×2 … |
| `rule5_unguarded` | 17 | 3 | `(6,3)`×2, `(7,3)`×2, `(8,3)`×2 … |
| `rule5b_final_p1` | 2 | 0 | `(6,3)`×1, `(7,3)`×1 |
| `rule5b_skip_or_above` | 1 | 0 | `(7,3)`×1 |
| `rule5b_stay1` | 2 | 0 | `(6,3)`×1, `(7,3)`×1 |
