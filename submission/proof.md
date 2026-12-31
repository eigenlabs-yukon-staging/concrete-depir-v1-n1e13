# Half-storage finite differences for all odd m, split download, copies and direct sums (n = 10^13)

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

The submission proves two cost theorems. Its headline is the copies conversion of one native point, and it
nominates three direct sums at `n = 10^13`:

* **Theorem I (split full download).** The servers store disjoint halves of the database and send them whole. The
  client selects `x_i` with a `2N + O(√N)` storage-access circuit.
* **Theorem II (half-storage finite differences, "FDH").** This is the two-server finite-difference scheme with
  an odd number `m` of variables and degree `D = (m+1)/2`. Each server stores the evaluations only at the points of
  weight at least `D`, which are exactly half of the cube. They sit at address `ψ(y) = (y_p ⊕ ¬y_{m−1})_{p<m−1}`,
  which identifies `y` with `¬y`. A read then costs only `2(m−1)` gates per server for all addresses together. The
  client masks out the blocks whose point falls outside the stored half, using a weight-threshold circuit. The query
  circuit is the starter's colex unranking construction applied to the complement subset of size `D' = (m−1)/2`,
  after a listed set of output-level repairs and a merge pass that remove its redundant gates. At this submission's
  instances `D'` is even. Correctness there is established by exhaustive evaluation on every rank, and irredundancy
  with the full replacement set by a scan run in the sandbox, both in `costs.py`.

The headline (copies of `fdh29`, rules §5.2) and the nominated direct sums `(X, a, Y, b)` give these candidates at
`n = 10^13`. They are computed by `checkers/depir_point.py`, and the last column lists the storage budgets `σ` of
rules §6.2 for which each candidate is feasible:

| Candidate | `W` | `S` | `C` | `L` | `P` | feasible `σ` |
|---|---:|---:|---:|---:|---:|---|
| `fdh29` copies (`k = 4`) | `286,051,008,736` | `35,184,372,088,832` | `286,051,008,541` | `1,144,285,306,122` | `410,463,226,560,512` | 4, 16, 64 |
| `524×fdh21 + split_3943713906688` | `2,450,843,357,664` | `19,976,359,858,176` | `2,450,843,324,437` | `9,803,547,814,680` | `151,406,744,784,896` | 2, 4, 16, 64 |
| `209×fdh21 + split_7584420241408` | `3,983,256,232,104` | `10,973,395,439,616` | `3,983,256,211,477` | `15,933,099,931,855` | `63,395,056,603,136` | 1.1, 2, 4, 16, 64 |
| `174×fdh21 + split_7988943167488` | `4,153,524,329,264` | `9,973,066,059,776` | `4,153,524,310,037` | `16,614,161,254,024` | `53,615,980,138,496` | 1, 1.1, 2, 4, 16, 64 |

The first row is the headline (claims 1–5). Relative to `n`, the four candidates have `(W/n, S/n)` =
`(0.0286, 3.5184)`, `(0.2451, 1.9976)`, `(0.3983, 1.0973)` and `(0.4154, 0.9973)`.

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
| `split_3943713906688` | `3,943,713,906,688` | 21 | `1,880,510` | `696,320` | `2,100,456` | `7,887,433,674,849` | `1,971,856,953,344`, `1,971,856,953,344` | `60,176,299` |
| `split_7584420241408` | `7,584,420,241,408` | 22 | `1,808,267` | `2,924,544` | `4,198,672` | `15,168,848,298,019` | `3,792,210,120,704`, `3,792,210,120,704` | `115,729,069` |
| `split_7988943167488` | `7,988,943,167,488` | 22 | `1,904,713` | `2,007,040` | `4,198,672` | `15,977,894,343,071` | `3,994,471,583,744`, `3,994,471,583,744` | `121,901,599` |

(`G_A = G_P = C_q = G_Q = 0`, `U_j = C_a,j = S_j`, `B_j = R_j`; both error bounds perfect.)

---

# Part II. Half-storage finite differences (Theorem II)

## II.0 Theorem

**Theorem II.** Let `m ≥ 7` be an odd integer. Put

    D = τ = (m + 1)/2,   D' = m − D = (m − 1)/2,   r1 = ⌊(D − 1)/2⌋,   r2 = D − 1 − r1   (so r1 + r2 = D − 1),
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

    G_Q = QC(m, D'),
    G_R = Σ_{s=2..r2} C(m, s) + Σ_{j=1,2} [ Θ(m, τ − r_j, τ + r_j) + Tr(m, r_j) + V_j − 1 ]
          + w·(V1 + V2) + w·(V1 + V2 − 1) + 3(w − 1),

where

    Z(m, D) = Σ_{p=0..m−1} Σ_{t=1..min(D, m−p)} C(m−p−1, t−1)·(2^p − V(p, D−t)),
    Θ(m, k_lo, k_hi) = Σ_{t=2..m} Σ_{k = max(1, k_lo − (m − t))}^{min(k_hi, t)} (1 if k ∈ {1, t} else 2),
    Tr(m, r) = Σ_{e=1..r} Σ_{l=e−1..m−1} C(l, e−1)·2·(2·min(r − e, m − 1 − l) + 1),

and `QC(m, D')` is the number of gates that feed the outputs of the *cleaned query circuit* `build_query_clean(m, D')`
of II.4.3: the starter's construction of Appendix A after the listed output-level repairs and a merge pass. The theorem
is stated for every odd `m ≥ 7` for which `build_query_clean(m, D')` computes `v' = 1_{S'}` on every rank. This holds at the listed instances (II.4.3), which is all that the listed points use. This is a procedure-defined count. `costs.py` builds the circuit and counts it at every listed point; it is
the **only** procedure-defined count in this submission. All other quantities are exact closed forms. The scored
costs are `W = max_j (w·V_j + 2(m−1)) = w·V2 + 2(m−1)`, `S = w·2^{m−1}`, `C = m + w·V2`, `L = QC(m, D') + G_R` and
`P = w·2^{m−1} + w·Z(m, D)`, with error bounds `ε_c = ε_p = 0`.

The listed instances are `m = 21` and `m = 29` (II.6), both with `r1 = r2 = (D − 1)/2`. For the smallest
instance, `m = 7`, we have `D = 4`, `D' = 3`, `r1 = 1`, `r2 = 2` and `(V1, V2) = (8, 29)`.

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
`q_2 = z ⊕ v'` with the circuit `build_query_clean(m, D')` of II.4.3 (built from the starter circuit of Appendix A), and sends `q_1 = z` to server 1 and `q_2` to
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
`costs.py` checks `Z(m, D)` against this circuit, built with folding and merging, for `m = 7, 9, 11`, and checks its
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

### II.4.3 Query: `G_Q = QC(m, D')`

The query circuit is `build_query_clean(m, D')` (`costs.py` Part A2'). Its inputs are the rank `s`
(`⌈log₂ C(m, D')⌉` wires, least significant first) and the coins `z`. It outputs `v'` and `q_2 = z ⊕ v'`. It is
obtained from the starter's circuit `build_query(m, D')` (Appendix A, code unchanged) by a deterministic procedure:

1. **Listed repairs.** `QC_REPAIR[(m, D')]` is a finite list of pairs `g ↦ (u, ν)`, where `g` and `u` are wire
   indices of `build_query(m, D')` and `ν ∈ {0, 1}`. Each consumer of `g` reads `u` (negated if `ν = 1`) instead of
   `g`. The lists are printed in the source: 12 pairs at `(21, 10)`, 17 at `(29, 14)`, none elsewhere.
2. **Rebuild and merge.** The circuit is rebuilt in post-order from the outputs `v'`, which keeps only gates that
   feed an output, using the starter's `Circuit.gate` (constant folding and structural hashing). Each gate's value
   vector is computed on a fixed sample of ranks: the first and last 4,096 ranks, the colex boundary ranks, 16,384
   seeded random ranks, and the listed ranks `QC_EXTRA` (two ranks at `(29, 14)`). A gate whose vector is constant,
   or equals the vector of an already built wire or its complement, is not built. Its consumers read the constant
   or that wire, and a negation is absorbed into each consumer's 4-bit table (`_neg_table`). An output `v'_p` that
   would be negated is given an explicit NOT gate. `q_2` is then built as in the starter, by
   `XOR(z_p, v'_p)`, or `XNOR(z_p, u)` when `v'_p = NOT u`.
3. Step 2 is repeated until a pass changes nothing.

The sample only *proposes* replacements. Lemma II.7 establishes correctness of the resulting circuit on every rank,
and Lemma II.11 establishes its irredundancy. `QC(m, D')` is the number of gates (two-input gates and NOT gates)
that feed `v'` or `q_2`. It is procedure-defined: `costs.py` builds and counts the circuit at every listed point,
giving `QC(21, 10) = 2,148` and `QC(29, 14) = 5,579` (the unrepaired starter circuits have
`Q = 2,161` and `5,598` gates).

**Lemma II.7 (query correctness at the listed instances).** For `(m, D') ∈ {(21, 10), (29, 14)}` and every rank
`s < C(m, D')` and every `z ∈ {0,1}^m`, `build_query_clean(m, D')` outputs `v' = 1_{S'}` (the `s`-th `D'`-subset in colex
order) and `q_2 = z ⊕ v'`.
*Proof (by exhaustive computation, `costs.py` Part A2, run inside `small_case_test`).* The output `v'` does not
depend on `z`: no path leads from a `z` wire to a `v'` output, since the `z` wires feed only the final XOR layer. So
`query_exhaustive_check(m, D')` evaluates the built circuit bit-sliced on **every** rank, `C(21, 10) = 352,716` and
`C(29, 14) = 77,558,760` ranks. It compares each `v'_p` with the membership column of `p` in the colex list, which is
generated from the recursive structure of colex order. That generator is itself checked against direct enumeration
on small cases, and the bit-sliced evaluator is checked against the starter's `evaluate_sliced` on random inputs.
For `q_2`, the test checks structurally that output `q_{2,p}` is the gate `XOR(z_p, v'_p)`, or `XNOR(z_p, u)` when
`v'_p = NOT u`, which gives `q_2 = z ⊕ v'` for every `z`. ∎

The starter's general correctness proof (Appendix A) is stated for odd `D` and for the unrepaired circuit. This
submission does not rely on it for correctness: Lemma II.7 covers exactly the circuits and instances used. Appendix A
only defines the starting circuit of the procedure above.

**Lemma II.11 (query irredundancy at the listed instances).** For `(m, D') ∈ {(21, 10), (29, 14)}`, let `g` be any
counted gate (two-input or NOT) of `build_query_clean(m, D')`. Let `r` be any of: `0`, `1`, an input wire of `g` or
its negation, or any existing wire of the circuit (rank inputs, coin inputs and gates) that is not a descendant of
`g`, or its negation. Then connecting every consumer of `g` to `r` instead (and `r` in place of `g` where `g` is an
output) changes some output `v'_p` or `q_{2,p}` on some valid execution `(s, z)`. This is the rules' §5 kind-3
standard with the full replacement set. In particular, no gate evaluates identically to a constant or to another
existing non-descendant wire, or its negation, on every valid execution: such a gate could be replaced by that wire
without changing any output.

*Proof (by computation in the sandbox: run `{"mode": "irredundancy", "k": 13}`, `costs.py` Part A3).* A
sample of valid executions is evaluated bit-sliced, one execution per lane, with coins `z` from a seeded generator.
For each counted gate `g`, `query_irredundancy_scan` complements `g` on every lane and propagates the change
event-driven through its consumers. The set `obs` holds the lanes on which some output `v'` or `q_2` changes. Lanes
are independent executions, and the replacement changes `g` exactly on the lanes where `val(r) ≠ val(g)`. So it
changes some output on some sampled execution iff `(val(r) ⊕ val(g)) ∧ obs ≠ 0`, and such a lane is an explicit
valid execution refuting the replacement. The scan tests every `r` above for every gate. For the any-wire part it
filters all wires on 64-lane words and confirms every candidate on all lanes, excluding descendants of `g` only
after a candidate matches. A gate is refuted if every `r` is refuted on the sample.

The run also reports that the cleaned circuits contain no NOT gates. Every counted gate is a two-input gate, so
the rules' absorbable-NOT case does not arise. The run uses, for each instance, a first pass on 2,048 seeded random ranks over all gates, and a second pass over
the gates the first pass left unrefuted. The second pass uses the structured ranks (the first and last 4,096 ranks
and the colex boundary ranks), seeded random ranks up to 40,000 lanes, and the listed ranks `QSCAN_EXTRA`. It
reports zero unrefuted gates at both instances (`(21, 10)`: 2,148 counted gates, 2,043 lanes in pass 1 leaving 202 gates, 40,000 lanes in pass 2 leaving 0; `(29, 14)`: 5,579 counted gates, 2,048 lanes in pass 1 leaving 872 gates, 40,003 lanes in pass 2 leaving 0). The repair list of step 1 was obtained the same way, by
applying one output-level replacement at a time, each confirmed by the exhaustive check of Lemma II.7, until the scan
was clean. ∎

*Remark (independent cross-check, not relied upon).* Outside the sandbox, the protected scanner
`checkers/odc_scan.py` (`scan_circuit_odc`, `full=True`, every rank `s < 352,716` and coins handled exactly) applied to
`build_query_clean(21, 10)` reports 2,148 counted gates and zero removable gates of every kind. This agrees with the
run above.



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
(`build_fdh_reconstruct`) for `m = 7, 9` with `w ∈ {1, 2, 4}`, for `m = 11` with `w ∈ {1, 2}` and for `m = 13, 15` with
`w = 1`, and asserts that its
size equals the closed form `fdh_GR(m, w)`. It checks the masks exhaustively, over every rank and every `z`, for
`m = 7, 9, 11`. It also runs the whole protocol end to end: preprocessing, the query circuit, both servers' `ψ`
reads, and this circuit. This is exhaustive over every `(s, z, c)` for `m = 7` with `w = 2`, and on pseudo-random
`(s, z, c)` for `m = 9, 11` (`w = 2`) and `m = 13` (`w = 1`), always on 64 random databases at once.
`m = 7, 11` have `r1 < r2`, and `m = 9, 13` have `r1 = r2`, which is the case of the listed points.

## II.5 No padding (rules §5)

1. *Stored bits.* Every stored block `ψ(y)`, `y ∈ H`, is read and output on some execution (for example
   `q_j = y`, `E = ∅`), and every bit of a read block is an answer bit. There are no headers, junk or alignment
   gaps: `2^{m−1}` blocks of exactly `w` bits, and no stored value is a constant, since `f_c(y)` for `|y| ≥ D`
   contains `a^c_T` for every `D`-set `T ⊆ y`.
2. *Message bits.* Every query bit is used by the server's address circuit. Every answer bit (block `E`, position
   `c'`) feeds the output when `c = c'` and `μ_{j,E} = 1`, which happens for some index and coins (take `S ⊇ E`, and
   `z` with `p_j ⊕ 1_E ∈ H`). No query or answer bit equals another bit of the same message on every execution:
   query bits are independent uniform bits, and answer bits are values `f_c(y)` at distinct `(c, y)`.
3. *Gates and reads* (rules §5 kind 3: no gate can be replaced by `0`, `1`, an input wire of it or its negation
   without changing some output on some valid execution). Reads are not static duplicates (II.4.2).
   - *Answer gates.* `¬t_p` is a NOT gate feeding only read addresses, which the rules exempt. Replacing
     `t_p = q_p ⊕ q_{m−1}` by any of `0, 1, q_p, ¬q_p, q_{m−1}, ¬q_{m−1}` changes bit `p` of the address of the read
     for `E = ∅` on some query. The server then reads the block of a different point of `H`, so its answer (the
     server's output) changes for some database.
   - *Preprocessing gates.* A gate of step `p` computes the new `F(y)` as the XOR of two non-constant values, each
     a XOR of a non-empty set of database bits. Later steps only XOR into `F(y)` values `F(y ⊕ e_{p'})`, `p' > p`, at
     points that differ from `y` in coordinate `p'`. Those were built from points differing from `y ⊕ e_{p'}` only
     below `p'`, so they never involve this gate. The stored value `F(y)`, `y ∈ H`, is therefore this gate's value
     XOR terms that do not depend on it. Each of the six replacements changes the gate's value by a non-zero affine
     form of the database (the gate value, its complement, the other operand, or its complement), so the stored value
     changes for some database.
   - *Query circuit:* Lemma II.11 (full replacement set, every counted gate, both listed instances).
   - *Reconstruction, steps 5–6* (accumulation ANDs, XOR chains, selection multiplexers). For a block `(j, E)`
     with `|E| ≤ r_j`, take `S ⊇ E` and coins with `p_j = 1_{S∖E}`. Then `p_j` is zero outside `S` (proof below),
     and on such an execution exactly one mask is 1, namely `μ_{j,E}`. Its received block holds the point `S` and
     equals `(a^c_S)_c`. *Proof:* `p_j ⊕ 1_E = S` has weight `D`, so the mask is 1. The other server's base
     `p_{j'} = p_j ⊕ 1_S = 1_E` is also zero outside `S`. For every `(j'', E'')` with `E'' ⊆ S`, the point
     `p_{j''} ⊕ 1_{E''}` has support in `S`, so its weight is at least `D` only if it equals `S`. For `j'' = j` this
     forces `E'' = E`, and for `j'' = j'` it forces `E'' = S ∖ E`, of size `D − |E| ≥ D − r_j > r_{j'}` (since
     `r_1 + r_2 = D − 1`), which is not in that ball. Masks with `E'' ⊄ S` are 0 by `π`. Call this the *single-block
     execution of `(j, E)`*. On it, `acc[b] = a^b_S` for every position `b`, and only the AND gate
     `t_{j,E,b} = μ_{j,E} ∧ y_{j,E,b}` is 1 in its chain (when `a^b_S = 1`). Every block can be made the single
     block, and the database bits `a^b_S` can be set freely. Each replacement then changes the output (index copy
     `c = b`):
     - For `t_{j,E,b}`: `0` fails on its single-block execution with `a^b_S = 1`; `1`, `μ` and `¬y` fail with
       `a^b_S = 0`; `¬μ` fails with `a^b_S = 1`; `y` fails on the single-block execution of another block
       `(j, E')`, where `μ_{j,E} = 0` and the output gains `y_{j,E,b} = f_b(rep(p_j ⊕ 1_E))`, a non-zero linear
       form.
     - For the chain gate `acc_κ = acc_{κ−1} ⊕ t_κ` (block order as in the circuit, `κ ≥ 2`), use single-block
       executions of block `ι` with value `a = a^b_S`: `acc_κ = [ι ≤ κ]·a` and `t_κ = [ι = κ]·a`, and the output
       is `acc_last = a`. Replacing by `0` fails at `ι ≤ κ`, `a = 1`; `1` and `¬acc_{κ−1}` fail at `ι > κ`,
       `a = 0`; `acc_{κ−1}` fails at `ι = κ`, `a = 1`; `t_κ` fails at `ι < κ`, `a = 1`; `¬t_κ` fails at `a = 0`.
     - For the multiplexer tree on `acc[0..w−1]`, the items are arbitrary bit vectors (set `a^b_S` per `b`). The
       four-execution argument of Part I.3 applies verbatim, with `y` replaced by the vector `(a^b_S)_b`.
   - *Reconstruction, steps 1–4* (predicates, thermometers, window trees, masks): the certificate below.
4. *Static duplicate reads:* none (II.4.2).
5. *Error-only subcircuits:* none; the scheme is perfect.

### II.5.1 Irredundancy certificate for the mask logic at the listed instances

**Lemma II.8 (effect of a mask fault).** Fix a single-gate fault in steps 1–4 and an execution (database, index
`i = w·s + c`, coins `z`). Let `𝓜` be the set of blocks `(j, E)` whose mask differs from the correct circuit's.
This set depends only on `(s, z)`, not on the database. The faulty output is the correct output XOR
`⊕_{(j,E)∈𝓜} f_c(y_{j,E})`, where `y_{j,E} = rep(p_j ⊕ 1_E) ∈ H` is the stored point of the block read for
`(j, E)`. In particular, on the database whose only non-zero coefficient is `a^c_T` (`|T| = D`, a valid database),
the output changes iff `#{(j, E) ∈ 𝓜 : T ⊆ y_{j,E}}` is **odd**.
*Proof.* Steps 5–6 are unchanged and output `⊕_{j,E} μ'_{j,E}·F_c(j,E)` with `F_c(j,E) = f_c(y_{j,E})`
(Lemma II.3), and `f_c(y) = ⊕_{T' ⊆ y, |T'| = D} a^c_{T'}`. ∎

So a fault is **not removable** as soon as one execution `(u, S)` and one `D`-set `T` give odd parity. Here
`u = p_1 ∈ {0,1}^m` is arbitrary, `S` is an arbitrary `D`-set, and the coins are `z = ¬u`. A fault in server 2's
logic is handled with the same `(u, S)` as that server's base `p_2`, i.e. with `z = u ⊕ v'`. Both servers' logic
is the same circuit, `build_therm`/tree/masks, on the literals of their own base, because `r1 = r2` at the listed
instances. The replacement sets correspond one to one under the literal polarities.

**Lemma II.9 (fault classes).** Let `E, E'` be tree nodes with `|E| = |E'| = e` and `max E = max E' = l`. For
every execution `(u, S)` there is an execution `(u', S')` such that the fault of a gate of `E` (AND or OR at entry
`k`, any replacement) on `(u, S)` and the same fault at `E'` on `(u', S')` change the same set of masks up to a
coordinate permutation `σ`, with stored points mapped by `σ`. The same holds for the mask gates and predicate gates
of `E` and `E'`.
*Proof.* Let `σ` be a permutation of `[m]` that maps `E ∖ {l}` onto `E' ∖ {l}` and fixes every coordinate
`≥ l`. Put `u' = σ(u)` and `S' = σ(S)`. The correct values `g_{F,k} = [|u ⊕ 1_F| ≥ k]` and `π_F = [F ⊆ S]` satisfy
`g_{σF,k}(u') = g_{F,k}(u)` and `π_{σF}(S') = π_F(S)`. The fault's inputs at `E'` (`u'_l = u_l` and the parent's
window, or `π` of the parent and `v'_l`) therefore have the same values as at `E`. The faulty values spread only to
the descendants `E ∪ F`, `F ⊆ {l+1, …, m−1}`, through gates that depend on these values and on `u` above `l`, which
`σ` fixes. The window radii `ρ = min(r − |·|, m − 1 − max ·)` agree. So the faulty descendant values at `E' ∪ F`
under `(u', S')` equal those at `E ∪ F` under `(u, S)`. For a predicate fault both servers' masks are compared with
`π_{E∪F}`, which is again preserved. Every other gate is correct in both circuits. Stored points map as
`rep(u' ⊕ 1_{σF}) = σ(rep(u ⊕ 1_F))`, so a witness `T` maps to `σ(T)`. ∎

Hence it suffices to treat one **class representative** per (gate type, `|E|`, `max E`, window entry `k`,
replacement), with representative node `{0, …, e−2} ∪ {l}`, and each thermometer gate individually. At `m = 21`
there are 8,694 classes and at `m = 29` there are 20,910. They cover every gate of steps 1–4 of both servers
and all six replacements of each.

**Certificate (`costs.py` Part E, run in the sandbox by `{"mode": "irredundancy", "k": 13}`).**
`FDHMaskModel(m).changed_blocks` computes `𝓜` for a class and an execution. It builds the thermometer with the same
`build_therm` code and transcribes the tree, mask and predicate gates of II.4.4 literally. It follows faulty values
only to descendants inside `S` for tree, thermometer and mask faults, since masks of nodes `⊄ S` are 0 through the
correct `π`; and only while a node's window differs from the correct one, since a node with a correct window has
correct descendants. `fdh_padding_model_test` checks it against the built circuit `build_fdh_reconstruct(m, 1)`,
which has every gate replaced in turn, on random faults of every kind and random executions at `m = 9, 11` (in the
small-case run). For each class, the file `pad_witness_<m>.txt` stores two small integers `(trial, j)`. They name a
candidate execution `(u, S) = pad_candidate(m, class, trial)` and a candidate `T = pad_T(…, j)`, both from a fixed
splitmix64 stream. `fdh_padding_certificate(m)` recomputes `𝓜` and asserts that the parity of Lemma II.8 is odd,
for **every** class at `m = 21` and `m = 29`. The witnesses were found by searching these streams offline; the
check itself needs no search.

**Lemma II.10 (wire level).** No wire of the mask logic is constant or equals another existing wire, or its
negation, on every valid execution. This covers the reviewer's wire-level test of rules §5 kind 3, which compares
with *any* non-descendant wire.
*Proof.* On valid executions, `u = p_j` ranges over all of `{0,1}^m` for every `S`, and `S` ranges over all
`D`-sets. Write `lit_E(u) = u ⊕ 1_E`. The wires compute the following functions.
- Thermometer: `T_{t,k} = [Σ_{p<t} u_p ≥ k]` with `1 ≤ k ≤ t`, `t ≥ 2`, and `A_{t+1,k} = T_{t,k−1} ∧ u_t` with
  `2 ≤ k ≤ t`.
- Tree: `g_{E,k} = [|lit_E(u)| ≥ k]` with `1 ≤ k < m`, and `a_{E,k} = ¬u_l ∧ [|lit_P(u)| ≥ k − 1]`.
- Predicates and masks: `π_E = [E ⊆ S]` and `μ_E = π_E ∧ g_{E,τ}`.

These are pairwise distinct, and none equals another's negation or an input literal:
- `π` and `μ` depend on `S`, while the others do not. `μ_E` depends on `u` and `π_E` does not. Different `E`
  give different `π_E` and `μ_E`.
- `T_{t,k}` (`t < m`) and `A_{t,k}` (`t < m`) depend exactly on `u_0..u_{t−1}`, and tree wires on all `m`
  coordinates. `A_{m,k}` vanishes whenever `u_{m−1} = 0`. A tree wire never does: `a_{E,k}` is forced to 0 by
  `u_l = 1` instead, and see the next items for `g`. (`T_{m,k}` *is* the root wire `g_{∅,k}`.)
- `T_{t,k}` is a symmetric threshold with a distinct `(t, k)` for each wire. `A_{t+1,k}` is not symmetric
  (`2 ≤ k ≤ t`).
- `g_{E,k}` is a threshold of literals, from which `E` (the coordinates where it decreases) and `k` can be read
  off. `a_{E,k}` vanishes whenever `u_l = 1`, which a threshold of `m` literals does only if it is their AND
  (`k = m`, outside every window). `a_{E,k}` determines `(l, P, k)`.
- The negation of `g_{E,k}` is `g_{[m]∖E, m−k+1}`, a function of a node outside the ball (`m − |E| > r`). The
  negation of `a_{E,k}` is 1 whenever `u_l = 1`. The negation of `T_{t,k}` is decreasing in every variable.
  Neither matches any listed wire. ∎

## II.6 Listed FDH native points

| id | `m` | `D` | `D'` | `r1`, `r2` | `n0` | `S_j` | `V1`, `V2` | `Z(m, D)` | `G_A,j` | `G_Q` | `G_R` |
|---|---:|---:|---:|---|---:|---:|---:|---:|---:|---:|---:|
| `fdh21` | 21 | 11 | 10 | 5, 5 | `11,557,797,888` | `34,359,738,368` | `27,896`, `27,896` | `7,654,460` | `40` | `2,148` | `3,656,706,365` |
| `fdh29` | 29 | 15 | 14 | 7, 7 | `2,541,445,447,680` | `8,796,093,022,208` | `2,182,396`, `2,182,396` | `2,863,150,440` | `56` | `5,579` | `286,071,325,081` |

The terms of `G_R`, in the order of Theorem II: predicates; thermometers `Θ` for servers 1 and 2; trees `Tr` for
servers 1 and 2; masks for servers 1 and 2; accumulation; selection:

| id | `Σ C(m, s)` | `Θ` (1, 2) | `Tr` (1, 2) | masks (1, 2) | accumulation | selection | `G_R` |
|---|---:|---:|---:|---:|---:|---:|---:|
| `fdh21` | `27,874` | `370`, `370` | `85,958`, `85,958` | `27,895`, `27,895` | `3,656,351,744` | `98,301` | `3,656,706,365` |
| `fdh29` | `2,182,366` | `714`, `714` | `6,851,226`, `6,851,226` | `2,182,395`, `2,182,395` | `286,050,975,744` | `98,301` | `286,071,325,081` |

Per-server quantities (`B_j = R_j`; the last column is `w·R_j + G_A,j`):

| id | `j` | `S_j` | `R_j` | `U_j` | `G_A,j` | `G_P,j` | `C_q,j` | `C_a,j` | `w·R_j + G_A,j` |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `fdh21` | 1 | `34,359,738,368` | `27,896` | `914,096,128` | `40` | `250,821,345,280` | `21` | `914,096,128` | `914,096,168` |
| `fdh21` | 2 | `34,359,738,368` | `27,896` | `914,096,128` | `40` | `250,821,345,280` | `21` | `914,096,128` | `914,096,168` |
| `fdh29` | 1 | `8,796,093,022,208` | `2,182,396` | `71,512,752,128` | `56` | `93,819,713,617,920` | `29` | `71,512,752,128` | `71,512,752,184` |
| `fdh29` | 2 | `8,796,093,022,208` | `2,182,396` | `71,512,752,128` | `56` | `93,819,713,617,920` | `29` | `71,512,752,128` | `71,512,752,184` |

---

# Part III. Nominations and candidates at `n = 10^13`

The native points are `fdh21` and `fdh29` (Theorem II), plus the three split points of I.4 (Theorem I). The
headline is the copies conversion (rules §5.2) of `fdh29` with `k = ⌈n/n0⌉ = 4`, which needs no nomination.
Each nomination `(X, a, Y, b)` uses one split point `Y` with `b = 1` and `a·n0_X + n0_Y = n` exactly. Both parts
are perfect, so `ε_p,X + ε_p,Y = 0 ≤ 2^{−128}` (rules §5.3).

| nomination `(X, a, Y, b)` | `a·n0_X` | `n0_Y` |
|---|---:|---:|
| `(fdh21, 524, split_3943713906688, 1)` | `6,056,286,093,312` | `3,943,713,906,688` |
| `(fdh21, 209, split_7584420241408, 1)` | `2,415,579,758,592` | `7,584,420,241,408` |
| `(fdh21, 174, split_7988943167488, 1)` | `2,011,056,832,512` | `7,988,943,167,488` |

The client cost of each sum, by rules §5.3, is `L = G_Q,X + G_Q,Y + D(n, n_X) + E(n, a·n_X) + D(n, n_Y) +
Sel(X, a) + Sel(Y, 1) + 3`. Its terms are:

| sum | `G_Q,X` | `G_Q,Y` | `D(n, n_X)` | `E(n, a·n_X)` | `D(n, n_Y)` | `Sel(X, a)` | `Sel(Y, 1)` | `L` |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| `524×fdh21 + split_3943713906688` | `2,148` | `0` | `548` | `49` | `254` | `1,916,114,136,829` | `7,887,433,674,849` | `9,803,547,814,680` |
| `209×fdh21 + split_7584420241408` | `2,148` | `0` | `548` | `53` | `175` | `764,251,630,909` | `15,168,848,298,019` | `15,933,099,931,855` |
| `174×fdh21 + split_7988943167488` | `2,148` | `0` | `548` | `51` | `174` | `636,266,908,029` | `15,977,894,343,071` | `16,614,161,254,024` |

The resulting candidates are in the Summary table. The headline is the copies conversion of `fdh29`, with
`(W, S, C, L, P) = (286,051,008,736; 35,184,372,088,832; 286,051,008,541; 1,144,285,306,122; 410,463,226,560,512)`. The check in `submission.json` gives the protected
`depir_point` checker exactly this payload, and it returns these values. For information, the copies conversions of
both FDH native points (rules §5.2), which the board also derives, are:

| candidate | `W` | `S` | `C` | `L` | `P` |
|---|---:|---:|---:|---:|---:|
| `fdh21` copies (`k = 866`) | `791,607,281,488` | `29,755,533,426,688` | `791,607,246,869` | `3,166,707,717,381` | `246,966,818,439,168` |
| `fdh29` copies (`k = 4`) | `286,051,008,736` | `35,184,372,088,832` | `286,051,008,541` | `1,144,285,306,122` | `410,463,226,560,512` |

# Part IV. The cost script

`costs.py` is standard-library Python with exact integers and is deterministic.

* **Part A** (Appendix A) contains the starter's `Circuit`, `build_unrank`, `build_query`, `Q`, `V`, `Z`,
  `check_unrank_invariant`, `branch_coverage_report` and its small-case test, renamed `query_small_case_test`. The
  construction code is verbatim. Three things changed: the target list is now `QPARAMS = [(21, 10), (29, 14)]`
  (the starter's `PARAMS` is not used), the supplementary list is now `REGIME_CASES = QPARAMS`, and some comments
  and docstrings were adapted.
* **Part A2** contains `query_exhaustive_check` (Lemma II.7), with the colex column generator `colex_columns` and
  the bit-sliced evaluator `_fast_eval`. **Part A2'** contains `build_query_clean`, `QC`, and the lists
  `QC_REPAIR` and `QC_EXTRA` (II.4.3). **Part A3** contains `query_irredundancy_scan` and the rank selection rules
  (Lemma II.11).
* **Part B** contains Theorem I: `split_GR` (the closed form), `build_split_reconstruct` (used by tests only) and
  `split_small_case_test`.
* **Part C** contains Theorem II: `fdh_point`, and `fdh_GR` with `therm_closed` (`Θ`) and `tree_count` (`Tr`). It
  also has the builders `build_therm` and `build_fdh_reconstruct`, used by the tests. The tests are
  `fdh_check_layout` (Lemma II.1, addresses, distinct reads), `fdh_check_preprocess` (`Z`), the size checks,
  `fdh_check_masks`, `fdh_check_end_to_end`, and the checks of `Θ` and `Tr` against built or enumerated counts.
* **Part D** lists the native points and nominations. `{"mode": "size", "k": 13}` prints them as cdp1
  decimal-string points, under `pts` and `noms`.
* **Part E** contains the fault model of the mask logic (`FDHMaskModel`), its test against the built circuit
  (`fdh_padding_model_test`), and the irredundancy certificate (`fdh_padding_certificate`, witness files
  `pad_witness_21.txt` and `pad_witness_29.txt`), as described in II.5.1.
* `{"mode": "small_case_test", "k": 13}` runs all tests (Part A, A2, B, C, and the Part E model test) in about 50 s
  using about 120 MB. `{"mode": "irredundancy", "k": 13}` checks every fault class of the mask logic at
  `m = 21` and `m = 29` (II.5.1), and runs the scan of Lemma II.11 at both query instances, in about 60 s in total.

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
     `D > m/2` with `S/n0` near 3 to 3.5 available.
  2. *Balls of radii* `r1 = ⌊(D−1)/2⌋` and `r2 = ⌈(D−1)/2⌉` (asymmetric when `D` is even).
  3. *Complement unranking:* the starter's query construction is reused unchanged on `S' = [m] \ S`, of size `D'`.
     It is used at even `D'`, outside the starter's stated range, with correctness checked exhaustively
     (Lemma II.7). The server's identity `ψ(¬y) = ψ(y)` absorbs the complement, so server 1 can be sent `z` itself.
  4. The split-download native points, and direct sums mixing the two, for the storage budgets `σ = 1, 1.1, 2`.
* Split download and the storage-access circuit: Chor–Goldreich–Kushilevitz–Sudan (trivial PIR), and Klein and
  Paterson (1980) for the `2N + O(√N)` multiplexer.

---

# Appendix A. The query circuit `build_query(m, D')` (reproduced from the starter submission)

The text below is the starter's description and proof of its query circuit (its §4.3), reproduced verbatim. **In
this appendix, `D` denotes this submission's `D' = (m − 1)/2`, `S` denotes `S'`, and `v` denotes `v'`.** The starter
states its proof for odd `D` with `3 ≤ D ≤ m/2`. This submission uses the construction at `(21, 10)` and
`(29, 14)`, where `D'` is even, so it relies on the text below only as the **definition** of the counted circuit
(the code in `costs.py` Part A, which is identical). The counted circuit is its repaired and merged form of II.4.3.
Correctness at these two instances is Lemma II.7 (exhaustive), and irredundancy is Lemma II.11. Where the text mentions
`costs.small_case_test()`, the same code is `query_small_case_test()` here, and it is called by `small_case_test()`.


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

**Gate counts at this submission's instances** (the starter circuit `build_query` and the counted cleaned circuit
`build_query_clean` of II.4.3):

| `(m, D')` | `C(m, D')` ranks | `Q(m, D')` (starter) | `QC(m, D')` (counted) |
|---|---:|---:|---:|
| `(21, 10)` | `352,716` | `2,161` | `2,148` |
| `(29, 14)` | `77,558,760` | `5,598` | `5,579` |

**Small-case test and branch coverage.** `query_small_case_test()` runs the starter's exhaustive test on the 10
`SMALL_CASES` `(6,3), (7,3), (8,3), (9,3), (10,3), (10,5), (11,3), (11,5), (14,7), (15,3)`. It checks every rank and
every mask `z`, and mechanically checks the invariant (I1)–(I3) at every step. It asserts with
`branch_coverage_report(SMALL_CASES, QPARAMS)` that every rule-level construction branch fired by the listed
instances `QPARAMS` is also fired by the exhaustive cases. It then runs the supplementary functional checks on
`REGIME_CASES = QPARAMS`. Per-branch firings:

| branch | firings in `SMALL_CASES` | firings in `QPARAMS` | exhaustive cases firing it |
|---|---:|---:|---|
| `block_hull_collapse` | 8 | 42 | `(15,3)`×8 |
| `carry_kb0` | 523 | 1,766 | `(6,3)`×8, `(7,3)`×16, `(8,3)`×22 … |
| `carry_kb1` | 536 | 1,677 | `(6,3)`×15, `(7,3)`×22, `(8,3)`×29 … |
| `const_zero` | 38 | 24 | `(6,3)`×3, `(7,3)`×3, `(8,3)`×3 … |
| `iv_hull_collapse` | 1 | 3 | `(15,3)`×1 |
| `rule1_skip_t1` | 63 | 26 | `(6,3)`×3, `(7,3)`×4, `(8,3)`×5 … |
| `rule2_trim_rem_w` | 176 | 294 | `(6,3)`×6, `(7,3)`×8, `(8,3)`×10 … |
| `rule3_cap_prefix_skip` | 18 | 23 | `(8,3)`×1, `(9,3)`×1, `(10,3)`×1 … |
| `rule3_only_msb_ge` | 1 | 0 | `(6,3)`×1 |
| `rule4_normal_kb0` | 346 | 1,587 | `(6,3)`×5, `(7,3)`×8, `(8,3)`×11 … |
| `rule4_normal_kb1` | 335 | 1,408 | `(6,3)`×7, `(7,3)`×11, `(8,3)`×16 … |
| `rule4b_1step_kb0` | 13 | 27 | `(6,3)`×1, `(7,3)`×1, `(8,3)`×1 … |
| `rule4b_1step_kb1` | 15 | 24 | `(6,3)`×1, `(7,3)`×1, `(8,3)`×1 … |
| `rule4b_multistep_kb1` | 2 | 15 | `(14,7)`×2 |
| `rule4b_pend_skip` | 4 | 56 | `(14,7)`×4 |
| `rule5_guarded` | 222 | 318 | `(6,3)`×7, `(7,3)`×10, `(8,3)`×13 … |
| `rule5_t1_dom` | 12 | 0 | `(6,3)`×2, `(7,3)`×2, `(8,3)`×2 … |
| `rule5_unguarded` | 17 | 2 | `(6,3)`×2, `(7,3)`×2, `(8,3)`×2 … |
| `rule5b_final_p1` | 2 | 0 | `(6,3)`×1, `(7,3)`×1 |
| `rule5b_skip_or_above` | 1 | 0 | `(7,3)`×1 |
| `rule5b_stay1` | 2 | 0 | `(6,3)`×1, `(7,3)`×1 |
