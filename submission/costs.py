"""Cost script (rules.md revision 6.4): half-storage finite differences, split full download, and their nominated
direct sums at n = 10^13.

Standard library only, exact integers, deterministic.  It evaluates exactly the expressions of the cost theorems of
proof.md and lists the native points and nominated direct sums of the submission.

  Part A  the starter query circuit build_query(m, D') (colex unranking of a D'-subset plus m XORs) and its exhaustive
          small-case test, reproduced verbatim from the challenge's starter submission (Apache-2.0), with only its
          target parameter list (QPARAMS) and supplementary functional list (REGIME_CASES) set to this submission's
          instances (which have even D', outside the starter's stated range; see Part A2).
  Part A2 exhaustive correctness check of the counted query circuit at this submission's instances (every rank).
  Part A2' the counted query circuit build_query_clean(m, D'): the starter circuit after the listed output-level
          repairs QC_REPAIR and a merge pass; G_Q = QC(m, D') is a procedure-defined count.
  Part A3 output-level irredundancy scan of build_query_clean at the listed instances (full replacement set).
  Part B  split full download: theorem I of proof.md (closed forms; the reconstruction circuit
          build_split_reconstruct is built only by its tests).
  Part C  half-storage finite differences (FDH): theorem II of proof.md (closed forms; the reconstruction circuit
          build_fdh_reconstruct used by the tests, and the layout, preprocessing, gate-count, mask and end-to-end
          protocol tests).  Every FDH count is a closed form; the only procedure-defined count is G_Q (Part A2').
  Part D  native points, nominations, entrypoint.
  Part E  fault model and irredundancy certificate of the FDH mask logic (witness files pad_witness_*.txt).
"""
from itertools import combinations
from math import comb
from functools import lru_cache
import json
import sys

W = 32768

def V(m, r):
    return sum(comb(m, s) for s in range(r + 1)) if r >= 0 else 0


def Z(m, D):
    """Gates of the subset zeta transform from the degree-D layer (§4.1)."""
    return sum(comb(m - p - 1, t - 1) * (2 ** p - V(p, D - t))
               for p in range(m) for t in range(1, min(D, m - p) + 1))


# ----------------------------------------------------------------------------- query circuit, counted exactly
# Gate-level builder (identical to the challenge's reference builder): any function of at most two input bits
# costs 1; wires, fan-out and constants are free; constants are folded and identical gates merged.
ZERO, ONE = -1, -2          # constant nodes


class Circuit:
    def __init__(self):
        self.nodes = []          # ("in",) or ("g", table, a, b) or ("not", a)
        self.memo = {}
        self.inputs = []

    # ----- construction -------------------------------------------------------------------------------
    def input(self):
        self.nodes.append(("in",))
        idx = len(self.nodes) - 1
        self.inputs.append(idx)
        return idx

    def NOT(self, a):
        if a == ZERO:
            return ONE
        if a == ONE:
            return ZERO
        node = self.nodes[a]
        if node[0] == "not":
            return node[1]
        key = ("not", a)
        if key not in self.memo:
            self.nodes.append(key)
            self.memo[key] = len(self.nodes) - 1
        return self.memo[key]

    def gate(self, table, a, b):
        """table: 4-bit integer, bit (2*x + y) is f(x, y)."""
        f = lambda x, y: (table >> (2 * x + y)) & 1
        consts = {ZERO: 0, ONE: 1}
        if a in consts and b in consts:
            return ONE if f(consts[a], consts[b]) else ZERO
        if a in consts or b in consts:                  # reduce to a function of one wire
            if a in consts:
                x = consts[a]; g0, g1 = f(x, 0), f(x, 1); w = b
            else:
                y = consts[b]; g0, g1 = f(0, y), f(1, y); w = a
            if g0 == g1:
                return ONE if g0 else ZERO
            return w if (g0, g1) == (0, 1) else self.NOT(w)
        if a == b:
            g0, g1 = f(0, 0), f(1, 1)
            if g0 == g1:
                return ONE if g0 else ZERO
            return a if (g0, g1) == (0, 1) else self.NOT(a)
        na, nb = self.nodes[a], self.nodes[b]
        if (na[0] == "not" and na[1] == b) or (nb[0] == "not" and nb[1] == a):
            if na[0] == "not" and na[1] == b:
                w, g0, g1 = b, f(1, 0), f(0, 1)        # a = NOT x, b = x
            else:
                w, g0, g1 = a, f(0, 1), f(1, 0)        # a = x, b = NOT x
            if g0 == g1:
                return ONE if g0 else ZERO
            return w if (g0, g1) == (0, 1) else self.NOT(w)
        if a > b:                                       # canonical order: swap arguments
            a, b = b, a
            table = sum(((table >> (2 * y + x)) & 1) << (2 * x + y) for x in (0, 1) for y in (0, 1))
        if table in (0b1100, 0b0011, 0b1010, 0b0101):   # depends on one argument only
            if table == 0b1100: return a                          # f = x
            if table == 0b0011: return self.NOT(a)
            if table == 0b1010: return b
            return self.NOT(b)
        if table == 0:
            return ZERO
        if table == 0b1111:
            return ONE
        key = ("g", table, a, b)
        if key not in self.memo:
            self.nodes.append(key)
            self.memo[key] = len(self.nodes) - 1
        return self.memo[key]

    def AND(self, a, b): return self.gate(0b1000, a, b)
    def OR(self, a, b): return self.gate(0b1110, a, b)
    def XOR(self, a, b): return self.gate(0b0110, a, b)
    def XNOR(self, a, b): return self.gate(0b1001, a, b)

    def MUX(self, s, a, b):
        """s ? b : a, as a XOR (s AND (a XOR b)): 3 gates."""
        return self.XOR(a, self.AND(s, self.XOR(a, b)))

    # ----- measurement ----------------------------------------------------------------------------------
    def size(self, outputs):
        """Gates reachable from the outputs (unused gates are not part of the circuit)."""
        seen, stack = set(), [o for o in outputs if o >= 0]
        while stack:
            v = stack.pop()
            if v in seen:
                continue
            seen.add(v)
            node = self.nodes[v]
            if node[0] == "g":
                stack += [u for u in node[2:] if u >= 0]
            elif node[0] == "not":
                if node[1] >= 0:
                    stack.append(node[1])
        return sum(1 for v in seen if self.nodes[v][0] != "in")

    def evaluate(self, values, outputs):
        val = {ZERO: 0, ONE: 1}
        for idx, v in zip(self.inputs, values):
            val[idx] = v
        for i, node in enumerate(self.nodes):
            if node[0] == "g":
                val[i] = (node[1] >> (2 * val[node[2]] + val[node[3]])) & 1
            elif node[0] == "not":
                val[i] = 1 - val[node[1]]
        return [val[o] for o in outputs]


def bits_of(value, width):
    return [(value >> p) & 1 for p in range(width)]          # least significant first


def from_bits(bits):
    return sum(b << p for p, b in enumerate(bits))


def add_constant(c, x, const, width):
    """x (list of wires, LSB first) + const mod 2^width; returns (sum wires, carry out wire)."""
    carry, out = ZERO, []
    for p in range(width):
        k = (const >> p) & 1
        xp = x[p] if p < len(x) else ZERO
        if k == 0:
            out.append(c.XOR(xp, carry)); carry = c.AND(xp, carry)
        else:
            out.append(c.XNOR(xp, carry)); carry = c.OR(xp, carry)
    return out, carry



IV_CAP = 8
BLOCK_CAP = 4


def _max_masked_on_interval(a, b, clear_mask):
    """Exact maximum of (x & ~clear_mask) over all integers x in [a, b]."""
    if clear_mask == 0:
        return b
    best = b & ~clear_mask
    for k in range(b.bit_length() - 1, -1, -1):
        if (b >> k) & 1:
            cand = (b & ~((1 << (k + 1)) - 1)) | ((1 << k) - 1)
            if cand >= a:
                v = cand & ~clear_mask
                if v > best:
                    best = v
    return best


def _check_multistep_r4b(p, t, j, const, cap_t):
    """True iff for every s in [const, cap_t) with carry c_{j-1} == 0, shifting y = s - const by +2^j
    preserves every downstream comparison [y_k >= C(p - k, t - k)] = 1 and every y_k mod 2^j until
    bit j is dropped (rem_w <= j or state t = 0 is reached)."""
    low = const & ((1 << j) - 1)
    if low == 0:
        return False
    s_min = (const & ~((1 << j) - 1)) + (1 << j)
    if s_min + (1 << j) < cap_t:
        return False
    lo = s_min - const
    hi = min(cap_t - 1, s_min + low - 1) - const
    if hi >= (1 << j):
        return False
    pp, tt = p - 1, t - 1
    while tt >= 1 and pp >= 0:
        c_next = comb(pp, tt)
        if lo < c_next or hi >= (1 << j):
            return False
        if tt == 1:
            return True
        rc_next = comb(pp, tt - 1)
        rw_next = max(1, (rc_next - 1).bit_length()) if rc_next > 1 else 0
        if rw_next <= j:
            return True
        lo -= c_next
        hi -= c_next
        pp -= 1
        tt -= 1
    return False


def build_unrank(c, s_wires, m, D, _trace_out=None, _branch_counts=None):
    """Uniform structural circuit for unrank_subset at every (m, D) (no size-capped pruning).

    Maintains physical state flags T ONLY for t in {1..D} (no dead tau_0 gate) together with a sound
    per-true-state interval over-approximation `bus_iv[t*]` (t* in {0..D}) and exact pending Rule-4b
    shift set `pending_shifts[t*]` (with at most one active shift per path: Rule 3 is gated on
    `not pending_shifts.get(t)`, while Rule 4b at `(p, t, j)` is eligible iff every pending shift
    `j1 in pending_shifts[t]` satisfies either `j1 >= rem_w and j < j1` or `j1 == j and carries[j][1] == 1`),
    satisfying the whole-range simulation invariant (I1)-(I3) of proof.md Appendix A.
    """
    ZERO_L, ONE_L = (ZERO, 0), (ZERO, 1)

    def _hit(name):
        if _branch_counts is not None:
            _branch_counts[name] = _branch_counts.get(name, 0) + 1

    def merge_iv_c(iv):
        if not iv:
            return []
        iv = sorted(iv)
        out = [list(iv[0])]
        for a, b in iv[1:]:
            if a <= out[-1][1] + 1:
                if b > out[-1][1]:
                    out[-1][1] = b
            else:
                out.append([a, b])
        res = [(a, b) for a, b in out]
        if len(res) > IV_CAP:
            _hit("iv_hull_collapse")
            return [(res[0][0], res[-1][1])]
        return res

    def mod_iv_c(iv, mod):
        out = []
        for a, b in iv:
            if b - a + 1 >= mod:
                return [(0, mod - 1)]
            ra, rb = a % mod, b % mod
            if ra <= rb:
                out.append((ra, rb))
            else:
                out.append((ra, mod - 1))
                out.append((0, rb))
        return merge_iv_c(out)

    def split_blocks_c(iv, width, fn):
        out = []
        step = 1 << width
        for a, b in iv:
            k, ke = a >> width, b >> width
            if ke - k > BLOCK_CAP:
                _hit("block_hull_collapse")
                out.append((k << width, ((ke + 1) << width) - 1))
                continue
            while k <= ke:
                off = k << width
                out.extend(fn(off, max(a - off, 0), min(b - off, step - 1)))
                k += 1
        return merge_iv_c(out)

    def lgate(table, a, b, allow_neg_out=True):
        wa, na = a
        wb, nb = b
        if na:
            table = sum(((table >> (2 * (1 - x) + y)) & 1) << (2 * x + y) for x in (0, 1) for y in (0, 1))
        if nb:
            table = sum(((table >> (2 * x + (1 - y))) & 1) << (2 * x + y) for x in (0, 1) for y in (0, 1))
        if wa == ZERO and wb == ZERO:
            return ONE_L if (table & 1) else ZERO_L
        if wa == ZERO:
            g0, g1 = table & 1, (table >> 1) & 1
            return (ONE_L if g0 else ZERO_L) if g0 == g1 else ((wb, 0) if (g0, g1) == (0, 1) else (wb, 1))
        if wb == ZERO:
            g0, g1 = table & 1, (table >> 2) & 1
            return (ONE_L if g0 else ZERO_L) if g0 == g1 else ((wa, 0) if (g0, g1) == (0, 1) else (wa, 1))
        if wa == wb:
            g0, g1 = table & 1, (table >> 3) & 1
            return (ONE_L if g0 else ZERO_L) if g0 == g1 else ((wa, 0) if (g0, g1) == (0, 1) else (wa, 1))
        if wa > wb:
            wa, wb = wb, wa
            table = sum(((table >> (2 * y + x)) & 1) << (2 * x + y) for x in (0, 1) for y in (0, 1))
        if table == 0:
            return ZERO_L
        if table == 15:
            return ONE_L
        if table == 0b1100:
            return (wa, 0)
        if table == 0b0011:
            return (wa, 1)
        if table == 0b1010:
            return (wb, 0)
        if table == 0b0101:
            return (wb, 1)
        if allow_neg_out and (table & 1):
            return (c.gate(table ^ 15, wa, wb), 1)
        return (c.gate(table, wa, wb), 0)

    T = {D: ONE_L}
    bus_iv = {D: [(0, comb(m, D) - 1)]}
    r4b_msb_only = {}
    pending_shifts = {D: frozenset()}
    r5b_fired = False
    s = [(w, 0) for w in s_wires]
    member_lits = [ZERO_L] * m

    for p in range(m - 1, -1, -1):
        max_cap = max(comb(p + 1, t) for t in T)
        w_s = max(1, (max_cap - 1).bit_length()) if max_cap > 1 else 0
        s = s[:w_s]
        bus_iv = ({t: mod_iv_c(iv, 1 << w_s) for t, iv in bus_iv.items() if t == 0 or t in T}
                  if w_s > 0 else {t: [(0, 0)] for t in bus_iv if t == 0 or t in T})

        if _trace_out is not None:
            _trace_out.append((p, dict(T), list(s), {k: list(v) for k, v in bus_iv.items()},
                               dict(r4b_msb_only), dict(pending_shifts), r5b_fired, w_s))

        incs, inc_unguarded, new_s_terms = {}, {}, []
        for t, Tt in T.items():
            if Tt == ZERO_L:
                continue
            const = comb(p, t)
            if const == 0:
                _hit("const_zero")
                incs[t] = Tt
                inc_unguarded[t] = False
                continue
            cap_t = comb(p + 1, t)
            if const >= cap_t:
                continue
            w_t = min(len(s), max(1, (cap_t - 1).bit_length()))
            rem_cap = comb(p, t - 1)
            rem_w = max(1, (rem_cap - 1).bit_length()) if rem_cap > 1 else 0
            neg = (1 << (w_t + 1)) - const

            only_msb_ge = (t in r4b_msb_only and r4b_msb_only[t] == (w_t - 1, const))
            if only_msb_ge:
                _hit("rule3_only_msb_ge")
            has_pend_t = bool(pending_shifts.get(t))
            carry, carries, skipped_mask = ZERO_L, [], 0
            for j in range(w_t):
                kb = (neg >> j) & 1
                carries.append((carry, kb))
                if only_msb_ge and j >= rem_w:
                    if j == w_t - 1:
                        carry = s[w_t - 1]
                    continue
                if not has_pend_t and kb == 1 and ((const >> j) & 1) == 0 and j >= rem_w:
                    hi_prefix = const & ~((1 << (j + 1)) - 1)
                    if (hi_prefix | (1 << j)) >= cap_t:
                        skipped_mask |= 1 << j
                        _hit("rule3_cap_prefix_skip")
                        continue
                _hit("carry_kb1" if kb else "carry_kb0")
                carry = lgate(0b1110, s[j], carry) if kb else lgate(0b1000, s[j], carry)

            can_omit = True
            mod_wt = 1 << w_t
            for t2, iv_raw in bus_iv.items():
                if t2 == t:
                    continue
                iv2 = mod_iv_c(iv_raw, mod_wt)
                if only_msb_ge:
                    if max((b_v for _, b_v in iv2), default=-1) < (1 << (w_t - 1)):
                        continue
                else:
                    if max((_max_masked_on_interval(a, b_v, skipped_mask) for a, b_v in iv2), default=-1) < const:
                        continue
                if t == 1 and t2 > 0:
                    const2 = comb(p, t2)
                    if const2 == 0 or (const2 <= const and min(len(s), max(1, (comb(p + 1, t2) - 1).bit_length())) >= w_t):
                        _hit("rule5_t1_dom")
                        continue
                can_omit = False
                break
            _hit("rule5_unguarded" if can_omit else "rule5_guarded")
            inc = carry if can_omit else lgate(0b1000, Tt, carry)
            incs[t] = inc
            inc_unguarded[t] = can_omit
            if t == 1:
                _hit("rule1_skip_t1")
            else:
                _hit("rule2_trim_rem_w")
                new_s_terms.append((t, const, cap_t, inc, carries, w_t, rem_w))
        if not incs:
            continue
        inc_list = list(incs.values())
        inc_any = ZERO_L
        for idx_i, inc in enumerate(inc_list):
            inc_any = lgate(0b1110, inc_any, inc, allow_neg_out=(idx_i < len(inc_list) - 1))
        member_lits[p] = inc_any

        r4_fold, r4b_applied = set(), {}
        for t, const, cap_t, inc, carries, w_t, rem_w in new_s_terms:
            pend_cur = pending_shifts.get(t, frozenset())
            for j in range(min(w_t, rem_w)):
                if any(not ((j1 >= rem_w and j < j1) or (j1 == j and carries[j][1] == 1)) for j1 in pend_cur):
                    _hit("rule4b_pend_skip")
                    continue
                if carries[j][0] != ZERO_L and _check_multistep_r4b(p, t, j, const, cap_t):
                    r4_fold.add((t, j))
                    rc1 = comb(p - 1, t - 2)
                    rw1 = max(1, (rc1 - 1).bit_length()) if rc1 > 1 else 0
                    kb_j = carries[j][1]
                    _hit(f"rule4b_{'1step' if (t - 1 == 1 or rw1 <= j) else 'multistep'}_kb{kb_j}")
                    if j == rem_w - 1:
                        s_min = (const & ~((1 << j) - 1)) + (1 << j)
                        r4b_applied[t] = (j, s_min - const)

        newT, new_bus_iv, new_msb, new_pend = {}, {}, {}, {}
        if 0 in bus_iv or 1 in incs:
            iv0 = list(bus_iv.get(0, []))
            if 1 in incs and 1 in bus_iv:
                w_1 = max(1, (comb(p + 1, 1) - 1).bit_length()) if comb(p + 1, 1) > 1 else 0
                iv0.extend(split_blocks_c(
                    bus_iv[1], w_1,
                    lambda off, lo, hi, pv=p: [(off + pv, off + pv)] if lo <= pv <= hi else [],
                ))
            if iv0:
                new_bus_iv[0] = merge_iv_c(iv0)
                new_pend[0] = frozenset()

        for t in (set(T) | {t - 1 for t in incs}) - {0}:
            stay = T.get(t, ZERO_L)
            is_final_m0 = (p == 1 and t == 1)
            inc_above = incs.get(t + 1, ZERO_L)
            skip_or_above = False
            if t in incs:
                if t == 1 and 0 not in bus_iv and p <= 4:
                    stay = (incs[1][0], 1 - incs[1][1])
                    r5b_fired = True
                    _hit("rule5b_stay1")
                    if not inc_unguarded.get(1, False):
                        skip_or_above = True
                        _hit("rule5b_skip_or_above")
                else:
                    if is_final_m0 and r5b_fired:
                        skip_or_above = True
                        _hit("rule5b_final_p1")
                    stay = lgate(0b0100, stay, incs[t],
                                 allow_neg_out=not (is_final_m0 and (inc_above == ZERO_L or skip_or_above)))
            newT[t] = stay if skip_or_above else lgate(0b1110, stay, inc_above, allow_neg_out=not is_final_m0)

            if newT[t] != ZERO_L:
                iv_list, pend_t = [], set()
                has_true_stay = (t in bus_iv and comb(p, t) > 0)
                if has_true_stay:
                    const_s, cap_s = comb(p, t), comb(p + 1, t)
                    w_s_t = max(1, (cap_s - 1).bit_length()) if cap_s > 1 else 0
                    iv_list.extend(split_blocks_c(
                        bus_iv[t], w_s_t,
                        lambda off, lo, hi, cs=const_s: [(off + lo, off + min(hi, cs - 1))] if lo <= cs - 1 else [],
                    ))
                has_true_above = ((t + 1) in bus_iv and (t + 1) in incs)
                if has_true_above:
                    const_ab, cap_ab, rem_ab = comb(p, t + 1), comb(p + 1, t + 1), comb(p, t)
                    rem_w_ab = max(1, (rem_ab - 1).bit_length()) if rem_ab > 1 else 0
                    w_ab = max(1, (cap_ab - 1).bit_length()) if cap_ab > 1 else 0
                    shifts_in = {j for tt, j in r4_fold if tt == t + 1 and j < rem_w_ab}
                    shifts_in |= {j for j in pending_shifts.get(t + 1, ()) if j < rem_w_ab}
                    pend_t |= shifts_in
                    hi_cap = ((1 << w_ab) - 1) if pending_shifts.get(t + 1) else (cap_ab - 1)
                    step_r = 1 << rem_w_ab

                    def _shift_blk(off_r, rlo, rhi, cab=const_ab, sr=step_r, sh=shifts_in):
                        ylo, yhi = (rlo - cab) & (sr - 1), (rhi - cab) & (sr - 1)
                        if (rhi - rlo) >= sr or ylo > yhi:
                            return [(off_r, off_r + sr - 1)]
                        res_r = [(off_r + ylo, off_r + yhi)]
                        for sj in sh:
                            res_r.append((off_r + min(sr - 1, ylo + (1 << sj)),
                                          off_r + min(sr - 1, yhi + (1 << sj))))
                        return res_r

                    def _sub_top(off, lo, hi, cab=const_ab, hcap=hi_cap, rw=rem_w_ab, sfn=_shift_blk):
                        slo, shi = max(lo, cab), min(hi, hcap)
                        if slo > shi:
                            return []
                        return [(off + a_r, off + b_r) for a_r, b_r in split_blocks_c([(slo, shi)], rw, sfn)]

                    iv_list.extend(split_blocks_c(bus_iv[t + 1], w_ab, _sub_top))
                new_bus_iv[t] = merge_iv_c(iv_list)
                new_pend[t] = frozenset(pend_t)
                if has_true_above and not has_true_stay and (t + 1) in r4b_applied and not pending_shifts.get(t + 1):
                    new_msb[t] = r4b_applied[t + 1]

        T = {t: v for t, v in newT.items() if v != ZERO_L}
        bus_iv, r4b_msb_only, pending_shifts = new_bus_iv, new_msb, new_pend
        if not T or p == 0:
            continue
        next_cap = max(comb(p, t) for t in T)
        next_w = max(1, (next_cap - 1).bit_length()) if next_cap > 1 else 0
        s = s[:next_w]
        for t, const, cap_t, inc, carries, w_t, rem_w in new_s_terms:
            ns = list(s)
            for j in range(min(next_w, w_t, rem_w)):
                cy, kb = carries[j]
                if (t, j) in r4_fold:
                    if kb == 0:
                        ns[j] = lgate(0b0110, ns[j], inc)
                    continue
                _hit("rule4_normal_kb1" if kb else "rule4_normal_kb0")
                flip = lgate(0b0100 if kb else 0b1000, inc, cy)
                ns[j] = lgate(0b0110, ns[j], flip)
            s = ns
    return [w_id if neg == 0 else c.NOT(w_id) for w_id, neg in member_lits]

def build_query(m, D):
    """The query circuit of proof.md Appendix A: inputs the rank s (b = ceil(log2 C(m, D)) wires, least significant first)
    and the mask z (m wires); outputs v = 1_S (m wires) and q2 = z XOR v (m wires).
    Returns (circuit, s wires, z wires, v outputs, q2 outputs)."""
    c = Circuit()
    width = max(1, (comb(m, D) - 1).bit_length())
    s = [c.input() for _ in range(width)]
    z = [c.input() for _ in range(m)]
    v = build_unrank(c, s, m, D)
    q2 = [
        c.XNOR(zj, c.nodes[vj][1]) if (vj >= 0 and c.nodes[vj][0] == "not") else c.XOR(zj, vj)
        for zj, vj in zip(z, v)
    ]
    return c, s, z, v, q2


_Q = {}


def Q(m, D):
    """GQ: the number of gates of build_query(m, D) that feed an output (§4.3)."""
    if (m, D) not in _Q:
        c, _, _, v, q2 = build_query(m, D)
        _Q[(m, D)] = c.size(q2 + v)
    return _Q[(m, D)]


# ----------------------------------------------------------------------------- small-case test (rules §8.5)
def _slice(table, x, y, mask):
    """A two-input gate applied to bit-sliced values: bit j of each integer is the wire's value on input j."""
    out = 0
    if table & 1:
        out |= ~x & ~y
    if table & 2:
        out |= ~x & y
    if table & 4:
        out |= x & ~y
    if table & 8:
        out |= x & y
    return out & mask


def evaluate_sliced(c, columns, outputs):
    """Evaluate the built circuit on many inputs at once; columns[i] is the bit-sliced value of input wire i."""
    count = max(column.bit_length() for column in columns) if columns else 0
    mask = (1 << count) - 1 if count else 0
    val = {ZERO: 0, ONE: -1}
    for wire, column in zip(c.inputs, columns):
        val[wire] = column
    for i, node in enumerate(c.nodes):
        if node[0] == "g":
            val[i] = _slice(node[1], val[node[2]] & mask, val[node[3]] & mask, mask)
        elif node[0] == "not":
            val[i] = ~val[node[1]] & mask
    return [val[o] & mask for o in outputs], mask


def colex_subsets(m, D):
    """All D-subsets of {0..m-1} in colex order, enumerated directly (not by the circuit's greedy rule)."""
    return sorted(combinations(range(m), D), key=lambda S: tuple(reversed(S)))


# Exhaustive small cases (every rank s in [0, C(m, D)) AND every mask z in {0, 1}^m is evaluated):
# (starter comment, adapted) these cover every rule-level branch of build_unrank fired by QPARAMS, including
# multi-step Rule 4b ((14, 7)) and interval/block hull collapses ((15, 3)).
SMALL_CASES = [(6, 3), (7, 3), (8, 3), (9, 3), (10, 3), (10, 5), (11, 3), (11, 5), (14, 7), (15, 3)]

# Supplementary functional checks at this submission's query instances (not claimed for §8.5 branch coverage).
REGIME_CASES = [(23, 11), (27, 13), (31, 15)]   # the query instances (m, D') used by this submission's listed points


def _rep_bits(val, width, times):
    """Tile a `width`-bit integer `val` `times` times by binary doubling."""
    res, cur, cur_w, n = 0, val, width, times
    while n:
        if n & 1:
            res = (res << cur_w) | cur
        n >>= 1
        if n:
            cur = (cur << cur_w) | cur
            cur_w <<= 1
    return res


def check_unrank_invariant(m, D):
    """Mechanically verify the whole-range simulation invariant (I1)-(I3) of proof.md Appendix A
    on EVERY valid rank s in [0, C(m, D)) and EVERY step p = m - 1 .. 0 of build_unrank(m, D)."""
    cap = comb(m, D)
    c = Circuit()
    width = max(1, (cap - 1).bit_length())
    s_wires = [c.input() for _ in range(width)]
    snaps = []
    _ = build_unrank(c, s_wires, m, D, _trace_out=snaps)
    mk = (1 << cap) - 1
    val = {ZERO: 0, ONE: mk}
    for bi, w in enumerate(s_wires):
        val[w] = int("".join("1" if (rk >> bi) & 1 else "0" for rk in range(cap - 1, -1, -1)), 2)
    for idx_n, nd in enumerate(c.nodes):
        if nd[0] == "g":
            val[idx_n] = _slice(nd[1], val[nd[2]], val[nd[3]], mk)
        elif nd[0] == "not":
            val[idx_n] = (~val[nd[1]]) & mk

    cur_t = [D] * cap
    cur_r = list(range(cap))
    for p, T_snap, s_snap, iv_snap, msb_snap, pend_snap, r5b_snap, w_s in snaps:
        t_cols = {tf: (val[w] ^ (mk if ng else 0)) for tf, (w, ng) in T_snap.items()}
        s_cols = [(val[w] ^ (mk if ng else 0)) for w, ng in s_snap]
        for rk in range(cap):
            ts, rs = cur_t[rk], cur_r[rk]
            # (I1) State flags: exact one-hot for all t >= 2, and for t = 1 unless Rule 5b fired (m, D in {(6,3),(7,3)})
            for tf, col in t_cols.items():
                got = (col >> rk) & 1
                if tf >= 2 or not r5b_snap:
                    assert got == (1 if ts == tf else 0), ("I1", m, D, rk, p, tf, ts, got)
                else:
                    if ts == 1:
                        assert got == 1, ("I1-r5b-1", m, D, rk, p)
                    elif ts == 0:
                        assert got == 0, ("I1-r5b-0", m, D, rk, p)
                    elif rs < p:
                        assert got == 1, ("I1-r5b-hi", m, D, rk, p, ts, rs)
            # (I3) Physical bus value lies in sound true-state interval set bus_iv[ts]
            s_bus = sum(((s_cols[bi] >> rk) & 1) << bi for bi in range(w_s))
            assert ts in iv_snap and any(a <= s_bus <= bv for a, bv in iv_snap[ts]), (
                "I3", m, D, rk, p, ts, rs, s_bus, iv_snap.get(ts)
            )
            # (I2) Low w_{ts} bits equal exact residual rs or Rule-4b shifted rs + 2^j (with shift j in pend_snap[ts])
            if ts >= 1:
                w_ts = min(w_s, max(1, (comb(p + 1, ts) - 1).bit_length()))
                s_lo = s_bus & ((1 << w_ts) - 1)
                if s_lo != rs:
                    diff = s_lo - rs
                    assert diff > 0 and (diff & (diff - 1)) == 0, ("I2-pow2", m, D, rk, p, ts, rs, s_lo)
                    j_sh = diff.bit_length() - 1
                    assert j_sh in pend_snap.get(ts, ()), ("I2-pend", m, D, rk, p, ts, j_sh, pend_snap.get(ts))
                    assert rs >= comb(p, ts) and rs < diff, ("I2-contract", m, D, rk, p, ts, rs, s_lo)
                if ts in msb_snap and msb_snap[ts] == (w_ts - 1, comb(p, ts)):
                    assert ((s_lo >> (w_ts - 1)) & 1) == (1 if rs >= comb(p, ts) else 0), ("I2-msb", m, D, rk, p, ts)
                c_pt = comb(p, ts)
                if rs >= c_pt:
                    cur_r[rk] = rs - c_pt
                    cur_t[rk] = ts - 1
    return cap * len(snaps)


def branch_coverage_report(cases=SMALL_CASES, target_params=None):
    """Return a deterministic per-branch coverage report over the exhaustive `cases` alone vs `target_params`
    (defaulting to `QPARAMS`): for each branch in `build_unrank`, records which exhaustive cases fire it,
    total firings in `cases`, and total firings in `target_params`. Asserts 0 uncovered branches."""
    if target_params is None:
        target_params = QPARAMS
    per_branch_exh = {}
    per_branch_cases = {}
    for m, D in cases:
        bc = {}
        c = Circuit()
        sw = [c.input() for _ in range(max(1, (comb(m, D) - 1).bit_length()))]
        build_unrank(c, sw, m, D, _branch_counts=bc)
        for name, cnt in bc.items():
            per_branch_exh[name] = per_branch_exh.get(name, 0) + cnt
            per_branch_cases.setdefault(name, []).append(((m, D), cnt))
    per_branch_par = {}
    for m, D in target_params:
        bc = {}
        c = Circuit()
        sw = [c.input() for _ in range(max(1, (comb(m, D) - 1).bit_length()))]
        build_unrank(c, sw, m, D, _branch_counts=bc)
        for name, cnt in bc.items():
            per_branch_par[name] = per_branch_par.get(name, 0) + cnt
    missing = sorted(set(per_branch_par) - set(per_branch_exh))
    assert not missing, ("uncovered_branches_in_QPARAMS", missing)
    rows = []
    for name in sorted(set(per_branch_exh) | set(per_branch_par)):
        rows.append({
            "branch": name,
            "exhaustive_firings": per_branch_exh.get(name, 0),
            "params_firings": per_branch_par.get(name, 0),
            "exhaustive_cases": per_branch_cases.get(name, []),
        })
    return rows


def query_small_case_test(cases=SMALL_CASES, regime_cases=None, verbose=False):
    """Exhaustively verify every (m, D) in `cases`:
      1. Mechanically checks the simulation invariant (I1)-(I3) of proof.md Appendix A on every rank s < C(m, D)
         and every step p = m - 1 .. 0 (covering (6, 3, 3) within the exhaustive sweep).
      2. Builds the exact counted query circuit `build_query(m, D)` and evaluates it exhaustively on EVERY
         valid input — every rank s < C(m, D) and every mask z in {0, 1}^m — via chunked bit-slicing,
         comparing v and q2 against 1_S and z XOR 1_S for the s-th D-subset S in colex order (enumerated
         directly by sorting and checked against s = sum_t C(c_t, t)).
      3. When `cases` is the default `SMALL_CASES`, verifies `branch_coverage_report()` (0 rule-level
         tags in `QPARAMS` missed by the exhaustive cases alone).

    The 10 default `SMALL_CASES` fire every rule-level tag of `build_unrank` that the query instances
    `QPARAMS` fire (asserted by `branch_coverage_report`; no branch coverage is claimed from `REGIME_CASES`).
    When `cases` is the default `SMALL_CASES` (or `regime_cases` is supplied explicitly), also runs
    supplementary functional checks on `REGIME_CASES` (up to 256 deduplicated deterministic (s, z)
    inputs per case).
    Returns the total number of (input, output wire) pairs checked; raises AssertionError on any mismatch."""
    if cases is SMALL_CASES:
        cov_rows = branch_coverage_report(cases, QPARAMS)
        if verbose:
            for r in cov_rows:
                first_cases = ", ".join(f"{p}:{n}" for p, n in r["exhaustive_cases"][:4])
                print(f"  {r['branch']:24s} exh={r['exhaustive_firings']:5d} params={r['params_firings']:6d} cases=[{first_cases}]")
    checked = 0
    for m, D in cases:
        check_unrank_invariant(m, D)
        subsets = colex_subsets(m, D)
        for s_value, S in enumerate(subsets):
            assert sum(comb(ct, t) for t, ct in enumerate(S, start=1)) == s_value
        c, s, z, v, q2 = build_query(m, D)
        assert c.size(q2 + v) == Q(m, D)
        block = 1 << m
        ones_blk = (1 << block) - 1
        z_cols = [int("".join("1" if (zv >> p) & 1 else "0" for zv in range(block - 1, -1, -1)), 2) for p in range(m)]
        z_flip = [ones_blk ^ zc for zc in z_cols]
        chunk = max(1, min(len(subsets), (1 << 18) // block))
        for off in range(0, len(subsets), chunk):
            end = min(len(subsets), off + chunk)
            cnt = end - off
            columns = []
            for bi in range(len(s)):
                col = 0
                for sv in range(end - 1, off - 1, -1):
                    col = (col << block) | (ones_blk if ((sv >> bi) & 1) else 0)
                columns.append(col)
            for p in range(m):
                columns.append(_rep_bits(z_cols[p], block, cnt))
            outs, _ = evaluate_sliced(c, columns, v + q2)
            for p in range(m):
                want_v, want_q2 = 0, 0
                for sv in range(end - 1, off - 1, -1):
                    in_s = (p in subsets[sv])
                    want_v = (want_v << block) | (ones_blk if in_s else 0)
                    want_q2 = (want_q2 << block) | (z_flip[p] if in_s else z_cols[p])
                assert outs[p] == want_v, ("v", m, D, p, off)
                assert outs[m + p] == want_q2, ("q2", m, D, p, off)
                checked += 2 * cnt * block

    if regime_cases is None:
        regime_cases = REGIME_CASES if cases is SMALL_CASES else ()
    for m, D in regime_cases:
        cap = comb(m, D)
        c, s_w, z_w, v_w, q2_w = build_query(m, D)
        assert c.size(q2_w + v_w) == Q(m, D)
        s_vals = list(range(min(32, cap))) + list(range(max(0, cap - 32), cap))
        for p_i in range(m - 1, -1, -1):
            for t_i in (1, D):
                if t_i <= p_i + 1 and D - t_i <= m - 1 - p_i:
                    pref = sum(comb(p_i + 1 + idx, t_i + idx + 1) for idx in range(D - t_i))
                    cv = comb(p_i, t_i)
                    for sv in (cv - 1, cv):
                        if 0 <= sv < comb(p_i + 1, t_i):
                            s_vals.append(pref + sv)
        h = 0x9E3779B97F4A7C15 ^ (m << 16) ^ D
        while len(s_vals) < 256:
            h = (h * 6364136223846793005 + 1442695040888963407) & ((1 << 64) - 1)
            s_vals.append(h % cap)
        s_vals = sorted(set(s_vals))[:256]
        z_vals = []
        for _ in range(len(s_vals)):
            h = (h * 6364136223846793005 + 1442695040888963407) & ((1 << 64) - 1)
            z_vals.append((h ^ (h >> 17)) & ((1 << m) - 1))
        cols = [int("".join("1" if (sv >> bi) & 1 else "0" for sv in reversed(s_vals)), 2) for bi in range(len(s_w))]
        cols += [int("".join("1" if (zv >> p_i) & 1 else "0" for zv in reversed(z_vals)), 2) for p_i in range(m)]
        outs, _ = evaluate_sliced(c, cols, v_w + q2_w)
        for idx_k, (sv, zv) in enumerate(zip(s_vals, z_vals)):
            S = [p_i for p_i in range(m) if (outs[p_i] >> idx_k) & 1]
            assert len(S) == D, ("weight", m, D, sv, S)
            assert sum(comb(ct, t_i) for t_i, ct in enumerate(S, start=1)) == sv, ("rank", m, D, sv, S)
            got_v = sum(1 << p_i for p_i in S)
            got_q2 = sum(((outs[m + p_i] >> idx_k) & 1) << p_i for p_i in range(m))
            assert got_q2 == (zv ^ got_v), ("q2", m, D, sv, zv)
            checked += 2 * m
    return checked
# =====================================================================================================================
# Part A2. Exhaustive correctness check of the query circuit at this submission's instances (proof.md II.4.3).
#   For each (m, D') in QPARAMS it evaluates build_query(m, D') bit-sliced on EVERY rank s < C(m, D') and compares v
#   with 1_{S'} for the s-th D'-subset S' in colex order (generated by the recursive colex structure below, checked
#   against colex_subsets on small cases); and it checks that output q2_p is the XOR (or, for a negated v_p, the
#   XNOR) gate of z_p and v_p, which gives q2 = z XOR v for every z.
# =====================================================================================================================
QX_CHUNK_BITS = 17


def hashlib_sha256(b):
    import hashlib
    return hashlib.sha256(b).digest() * 16
_qx_memo = {}


def colex_columns(mm, d, lo, hi):
    """Bit-sliced membership columns of the colex-ordered d-subsets of [mm] with ranks lo..hi-1: a tuple of mm
    integers whose bit j is [p in S_(lo + j)].  Colex order lists the d-subsets of [mm - 1] first (ranks below
    C(mm - 1, d)) and then {mm - 1} union the (d - 1)-subsets of [mm - 1], each part in colex order."""
    if d == 0:
        return tuple([0] * mm)
    if d == mm:
        return tuple([1] * mm)
    C = comb(mm, d)
    whole = lo == 0 and hi == C and C <= (1 << QX_CHUNK_BITS)
    if whole and (mm, d) in _qx_memo:
        return _qx_memo[(mm, d)]
    split = comb(mm - 1, d)
    cols = [0] * mm
    la = 0
    if lo < split:
        A = colex_columns(mm - 1, d, lo, min(hi, split))
        la = min(hi, split) - lo
        for p in range(mm - 1):
            cols[p] = A[p]
    if hi > split:
        b0, b1 = max(lo, split) - split, hi - split
        B = colex_columns(mm - 1, d - 1, b0, b1)
        for p in range(mm - 1):
            cols[p] |= B[p] << la
        cols[mm - 1] = ((1 << (b1 - b0)) - 1) << la
    res = tuple(cols)
    if whole:
        _qx_memo[(mm, d)] = res
    return res


def _fast_eval(c, columns, outputs, mask):
    """Bit-sliced evaluation of the built circuit (same semantics as evaluate_sliced: bit j of each integer is the
    wire's value on input j; table bit 2x + y is the gate's output on (x, y)), with one bitwise expression per table."""
    val = {ZERO: 0, ONE: mask}
    for wire, column in zip(c.inputs, columns):
        val[wire] = column
    for i, node in enumerate(c.nodes):
        if node[0] == "g":
            t, x, y = node[1], val[node[2]], val[node[3]]
            if t == 8:
                r = x & y
            elif t == 14:
                r = x | y
            elif t == 6:
                r = x ^ y
            elif t == 2:
                r = (x ^ y) & y
            elif t == 4:
                r = (x ^ y) & x
            else:
                r = _slice(t, x, y, mask)
            val[i] = r
        elif node[0] == "not":
            val[i] = val[node[1]] ^ mask
    return [val[o] for o in outputs]


QX_FAIL = None                # offline search hook (search_qc.py); None in every submitted run


def query_exhaustive_check(m, D):
    """See the Part A2 header.  Returns the number of (rank, output wire) pairs checked."""
    for mm, dd in ((6, 3), (9, 4), (10, 5), (12, 6)):
        subs = colex_subsets(mm, dd)
        cols = colex_columns(mm, dd, 0, len(subs))
        assert all(cols[p] == sum(1 << j for j, S in enumerate(subs) if p in S) for p in range(mm))
        cols = colex_columns(mm, dd, 3, len(subs) - 2)
        assert all(cols[p] == sum(1 << (j - 3) for j, S in enumerate(subs) if p in S and 3 <= j < len(subs) - 2)
                   for p in range(mm))
    c, s, z, v, q2 = build_query_clean(m, D)
    assert c.size(q2 + v) == QC(m, D)
    for p in range(m):                                   # q2_p = z_p XOR v_p structurally
        nd = c.nodes[q2[p]]
        assert nd[0] == "g"
        vp = v[p]
        if vp >= 0 and c.nodes[vp][0] == "not":
            assert {nd[2], nd[3]} == {z[p], c.nodes[vp][1]} and nd[1] == 0b1001, ("q2 xnor", m, D, p)
        else:
            assert {nd[2], nd[3]} == {z[p], vp} and nd[1] == 0b0110, ("q2 xor", m, D, p)
    cone, stack = set(), [o for o in v if o >= 0]        # v does not depend on z: no z wire in the cone of v
    while stack:
        i = stack.pop()
        if i in cone or i < 0:
            continue
        cone.add(i)
        nd = c.nodes[i]
        if nd[0] == "g":
            stack += [nd[2], nd[3]]
        elif nd[0] == "not":
            stack.append(nd[1])
    assert not cone & set(z), ("z in cone of v", m, D)
    cap = comb(m, D)
    L = 1 << QX_CHUNK_BITS
    # the fast evaluator agrees with the starter's evaluate_sliced (random columns, every gate of the circuit)
    hseed, lanes = 99991, 4096
    rcols = []
    for _ in range(len(s) + m):
        hseed = (hseed * 6364136223846793005 + 1442695040888963407) % (1 << 64)
        rcols.append(int.from_bytes(hashlib_sha256(hseed.to_bytes(8, "little")), "little") % (1 << lanes))
    rcols[0] |= 1 << (lanes - 1)
    allw = [i for i, nd in enumerate(c.nodes) if nd[0] in ("g", "not")]
    ref, rmask = evaluate_sliced(c, rcols, allw)
    assert _fast_eval(c, rcols, allw, rmask) == ref
    pat = []
    for bi in range(min(len(s), QX_CHUNK_BITS)):
        col, per = ((1 << (1 << bi)) - 1) << (1 << bi), 1 << (bi + 1)
        while per < L:
            col |= col << per
            per <<= 1
        pat.append(col & ((1 << L) - 1))
    checked = 0
    for lo in range(0, cap, L):
        hi = min(cap, lo + L)
        mk = (1 << (hi - lo)) - 1
        cols = [(pat[bi] & mk) if bi < QX_CHUNK_BITS else (mk if (lo >> bi) & 1 else 0) for bi in range(len(s))]
        cols += [mk] + [0] * (m - 1)                     # z (does not influence v); the first column fixes the width
        outs = _fast_eval(c, cols, v, mk)
        want = colex_columns(m, D, lo, hi)
        for p in range(m):
            if QX_FAIL is not None and outs[p] & mk != want[p]:
                d = (outs[p] & mk) ^ want[p]
                QX_FAIL.append(lo + (d & -d).bit_length() - 1)
                return -1
            assert outs[p] & mk == want[p], ("query exhaustive", m, D, lo, p)
        checked += (hi - lo) * m
    return checked



# =====================================================================================================================
# Part A2'. The cleaned query circuit (proof.md II.3.2).  The starter construction of Appendix A, rebuilt gate by
# gate in topological order with one extra rule: a gate whose value vector on a fixed sample of valid executions
# equals that of an earlier wire, or of its negation, is not created and its consumers read that wire (a negation is
# absorbed into each consumer's table).  Outputs v'_p are kept positive (an explicit NOT if needed) and q2 is built
# as in the starter.  The pass repeats until nothing changes.  The sample only proposes merges: correctness of the
# result is established by query_exhaustive_check on every rank (Part A2), and its irredundancy by Part A3.
# =====================================================================================================================
_QC = {}
# ranks that separate wires the random sample alone would wrongly merge (found by search_qc.py)
QC_EXTRA = {(29, 14): [40105100, 40115212]}
# output-level replacements applied to the starter circuit (gate index -> (existing wire, negated)), Lemma II.11
QC_REPAIR = {
    (21, 10): {995: (1033, False), 1198: (1238, False), 1381: (999, False), 1421: (584, False), 1422: (585, False),
               1423: (1000, False), 1424: (1001, False), 1572: (1606, False), 1610: (785, False),
               1722: (1747, False), 1725: (1742, False), 2076: (2084, False)},
    (29, 14): {1521: (416, False), 1869: (626, False), 2224: (437, False), 2225: (438, False), 2620: (2683, False),
               2983: (3040, False), 3321: (56, False), 3329: (3392, False), 4316: (4374, False), 4322: (4369, False),
               4327: (4365, False), 4598: (4637, False), 4811: (4852, False), 5015: (5049, False),
               5167: (5192, False), 5170: (5187, False), 5521: (5529, False)},
}


def _neg_table(t, which):
    """Table of f(NOT x, y) (which = 0) or f(x, NOT y) (which = 1); bit 2x + y holds f(x, y)."""
    r = 0
    for x in (0, 1):
        for y in (0, 1):
            sx, sy = (x ^ 1, y) if which == 0 else (x, y ^ 1)
            r |= ((t >> (2 * sx + sy)) & 1) << (2 * x + y)
    return r


def _clean_pass(c0, s0, z0, v0, m, D, ranks, repl=None):
    repl = repl or {}
    N = len(ranks)
    mask = (1 << N) - 1
    c = Circuit()
    s = [c.input() for _ in s0]
    z = [c.input() for _ in z0]
    val = {ZERO: 0, ONE: mask}
    for b, w in enumerate(s):
        val[w] = sum(((r >> b) & 1) << j for j, r in enumerate(ranks))
    for w in z:
        val[w] = 0                      # coins do not enter the cone of v' (asserted in Part A2)
    lit = {ZERO: (ZERO, False), ONE: (ONE, False)}
    for a, b in zip(s0, s):
        lit[a] = (b, False)
    for a, b in zip(z0, z):
        lit[a] = (b, False)
    seen = {}
    for w in s:
        seen.setdefault(val[w], w)
    changed = False
    back = {}

    def deps(u):
        if u in repl:
            return [repl[u][0]] if repl[u][0] >= 0 else []
        nd = c0.nodes[u]
        if nd[0] == "g":
            return [x for x in nd[2:] if x >= 0]
        if nd[0] == "not":
            return [nd[1]] if nd[1] >= 0 else []
        return []
    order, done, st = [], set(), [(o, False) for o in reversed(v0) if o >= 0]
    while st:                                          # post-order DFS from the outputs
        u, ex = st.pop()
        if ex:
            if u not in done:
                done.add(u)
                order.append(u)
            continue
        if u in done:
            continue
        st.append((u, True))
        st += [(x, False) for x in reversed(deps(u)) if x not in done]
    for i in order:
        nd = c0.nodes[i]
        if i in repl:
            tw, tn = repl[i]
            w, ng = lit[tw]
            lit[i] = (w, ng != tn)
            changed = True
            continue
        if nd[0] == "not":
            if nd[1] in lit:
                w, ng = lit[nd[1]]
                lit[i] = (w, not ng)
            continue
        if nd[0] != "g" or nd[2] not in lit or nd[3] not in lit:
            continue
        (wa, na), (wb, nb) = lit[nd[2]], lit[nd[3]]
        t = nd[1]
        if na:
            t = _neg_table(t, 0)
        if nb:
            t = _neg_table(t, 1)
        vec = _slice(t, val[wa], val[wb], mask)
        if vec == 0 or vec == mask:
            lit[i] = (ONE if vec else ZERO, False)
            changed = True
            continue
        if vec in seen:
            lit[i] = (seen[vec], False)
            changed = True
            continue
        if vec ^ mask in seen:
            lit[i] = (seen[vec ^ mask], True)
            changed = True
            continue
        g = c.gate(t, wa, wb)
        if g in (ZERO, ONE) or c.nodes[g][0] != "g":
            lit[i] = (c.nodes[g][1], True) if (g >= 0 and c.nodes[g][0] == "not") else (g, False)
            changed = True
            continue
        val[g] = vec
        seen[vec] = g
        back.setdefault(g, i)
        lit[i] = (g, False)
    v = []
    for o in v0:
        w, ng = lit[o]
        v.append(c.NOT(w) if ng else w)
    q2 = [c.XNOR(zj, c.nodes[vj][1]) if (vj >= 0 and c.nodes[vj][0] == "not") else c.XOR(zj, vj)
          for zj, vj in zip(z, v)]
    for a, b in zip(s0 + z0, s + z):
        back[b] = a
    return c, s, z, v, q2, changed, back


def build_query_clean(m, D, with_back=False):
    """Returns (circuit, s wires, z wires, v' outputs, q2 outputs) of the cleaned query circuit."""
    c, s, z, v, q2 = build_query(m, D)
    repl = QC_REPAIR.get((m, D), {})
    total = None
    if comb(m, D) <= 40000:                            # small instances: every rank
        ranks = list(range(comb(m, D)))
    else:
        ranks = sorted(set(query_scan_ranks(m, D, 0)) | set(query_random_ranks(m, D, 16384, 31 * m + D))
                       | set(QC_EXTRA.get((m, D), ())))
    while True:
        c, s, z, v, q2, changed, back = _clean_pass(c, s, z, v, m, D, ranks, repl)
        repl = None
        total = back if total is None else {k: total[x] for k, x in back.items()}
        if not changed:
            return (c, s, z, v, q2, total) if with_back else (c, s, z, v, q2)


def QC(m, D):
    """GQ of the cleaned query circuit: its gates that feed an output."""
    if (m, D) not in _QC:
        c, _, _, v, q2 = build_query_clean(m, D)
        _QC[(m, D)] = c.size(q2 + v)
    return _QC[(m, D)]

# =====================================================================================================================
# Part A3. Output-level irredundancy scan of the query circuit at the listed (m, D') (proof.md Lemma II.11).
# Each lane of a bit-sliced evaluation is one valid execution (rank, coins z).  For a counted gate g, obs is the set
# of lanes on which complementing g changes some circuit output (v' and q2, as in checkers/odc_scan.py).  Since lanes
# are independent executions, replacing g by a wire or constant r changes an output on some lane iff
# (val[r] XOR val[g]) AND obs != 0.  A gate is reported only if some replacement r leaves every output unchanged on
# every lane of the sample; a sample with zero reports therefore certifies the whole circuit (each refutation is an
# explicit valid execution).  The replacement set is a superset of the rules' set: 0, 1, both input wires and their
# negations, and every existing wire that is not a descendant of g, and its negation.
# =====================================================================================================================
def query_random_ranks(m, D, N, seed):
    rng = _SplitMix(seed)
    cap = comb(m, D)
    return sorted({rng.below(cap) for _ in range(N)})


def query_scan_ranks(m, D, n_random, extra=()):
    """First and last 4096 ranks, the colex boundary ranks C(p, t) - 2 .. C(p, t) + 1 behind every prefix, seeded
    random ranks until n_random lanes, and the listed extra ranks (all ranks if C(m, D) <= n_random)."""
    cap = comb(m, D)
    if 0 < cap <= n_random:
        return list(range(cap))
    vals = set(range(4096)) | set(range(cap - 4096, cap))
    for p in range(m - 1, -1, -1):
        for t in range(1, D + 1):
            if t <= p + 1 and D - t <= m - 1 - p:
                pref = sum(comb(p + 1 + i, t + i + 1) for i in range(D - t))
                cv = comb(p, t)
                for sv in (cv - 2, cv - 1, cv, cv + 1):
                    if 0 <= sv < comb(p + 1, t):
                        vals.add(pref + sv)
    rng = _SplitMix(1000003 * m + D)
    while len(vals) < n_random:
        vals.add(rng.below(cap))
    vals |= set(extra)
    return sorted(vals)


def query_irredundancy_scan(m, D, ranks, seed=1, only=None, circ=None):
    import heapq
    c, s, z, v, q2 = circ if circ is not None else build_query_clean(m, D)
    nodes = c.nodes
    outs = v + q2
    out_set = set(outs)
    N = len(ranks)
    mask = (1 << N) - 1
    rng = _SplitMix(seed * 7919 + m)
    zs = [rng.below(1 << m) for _ in range(N)]
    cols = []
    for b in range(len(s)):
        cols.append(sum(((r >> b) & 1) << j for j, r in enumerate(ranks)))
    zcols = [sum(((zz >> p) & 1) << j for j, zz in enumerate(zs)) for p in range(m)]
    reach, st = set(), [u for u in outs if u >= 0]
    while st:
        u = st.pop()
        if u < 0 or u in reach:
            continue
        reach.add(u)
        nd = nodes[u]
        if nd[0] == "g":
            st += [nd[2], nd[3]]
        elif nd[0] == "not":
            st.append(nd[1])
    val = {ZERO: 0, ONE: mask}
    for w, col in zip(s, cols):
        val[w] = col
    for w, col in zip(z, zcols):
        val[w] = col
    for i, nd in enumerate(nodes):
        if nd[0] == "g":
            val[i] = _slice(nd[1], val[nd[2]], val[nd[3]], mask)
        elif nd[0] == "not":
            val[i] = val[nd[1]] ^ mask
    cons = {u: [] for u in reach}
    for u in reach:
        nd = nodes[u]
        for a in ((nd[2], nd[3]) if nd[0] == "g" else (nd[1],) if nd[0] == "not" else ()):
            if a >= 0 and u not in cons[a]:
                cons[a].append(u)
    gates = sorted(u for u in reach if nodes[u][0] in ("g", "not"))
    ngates = len(gates)
    nnot = sum(1 for u in gates if nodes[u][0] == "not")
    if only is not None:
        gates = sorted(set(only) & set(gates))
    wires = sorted(reach)                                      # every existing wire: inputs and gates
    M64 = (1 << 64) - 1
    chunk = {}

    def ctab(k):
        if k not in chunk:
            chunk[k] = [(val[w] >> (64 * k)) & M64 for w in wires]
        return chunk[k]

    def desc(g):
        seen, st = set(), [g]
        while st:
            u = st.pop()
            for x in cons[u]:
                if x not in seen:
                    seen.add(x)
                    st.append(x)
        return seen

    findings = []
    for g in gates:
        new = {g: val[g] ^ mask}
        heap = list(cons[g])
        heapq.heapify(heap)
        queued = set(heap)
        while heap:
            u = heapq.heappop(heap)
            nd = nodes[u]
            if nd[0] == "g":
                nv = _slice(nd[1], new.get(nd[2], val[nd[2]]), new.get(nd[3], val[nd[3]]), mask)
            else:
                nv = new.get(nd[1], val[nd[1]]) ^ mask
            if nv != val[u]:
                new[u] = nv
                for x in cons[u]:
                    if x not in queued:
                        queued.add(x)
                        heapq.heappush(heap, x)
        obs = 0
        for o in out_set:
            if o in new:
                obs |= new[o] ^ val[o]
        vg = val[g]
        nd = nodes[g]
        cand = [("const:0", 0), ("const:1", mask)]
        for a in ((nd[2], nd[3]) if nd[0] == "g" else (nd[1],)):
            cand += [("wire:%d" % a, val[a]), ("not_wire:%d" % a, val[a] ^ mask)]
        hit = [lbl for lbl, bits in cand if not ((bits ^ vg) & obs)]
        if not hit:                                            # any non-descendant wire or its negation
            live = list(range(len(wires)))
            o2, k = obs, 0
            while o2 and len(live) > 4:
                if o2 & M64:
                    t, ok_, vk = ctab(k), o2 & M64, (vg >> (64 * k)) & M64
                    live = [i for i in live if not ((t[i] ^ vk) & ok_) or not ((t[i] ^ vk ^ M64) & ok_)]
                o2 >>= 64
                k += 1
            if live:
                dg = None
                for i in live:
                    w = wires[i]
                    if w == g:
                        continue
                    for lbl, bits in (("other:%d", val[w]), ("not_other:%d", val[w] ^ mask)):
                        if not ((bits ^ vg) & obs):
                            dg = desc(g) if dg is None else dg
                            if w not in dg:
                                hit.append(lbl % w)
        if hit:
            findings.append((g, hit))
    return {"gates": ngates, "not_gates": nnot, "scanned": len(gates), "lanes": N, "wires": len(wires), "findings": findings}


# ranks added to the second pass (found by an offline search over all ranks; Lemma II.11)
QSCAN_EXTRA = {(29, 14): [73968830]}


def query_irredundancy_certificate(m, D):
    """Lemma II.11: pass 1 on 2,048 seeded random ranks over every counted gate, pass 2 on the structured ranks,
    seeded random ranks up to 40,000 lanes and QSCAN_EXTRA, over the gates pass 1 left unrefuted."""
    circ = build_query_clean(m, D)
    r1 = query_random_ranks(m, D, 2048, m)
    a = query_irredundancy_scan(m, D, r1, seed=1, circ=circ)
    left = [g for g, _ in a["findings"]]
    r2 = query_scan_ranks(m, D, 40000, sorted(set(QSCAN_EXTRA.get((m, D), ())) | set(QC_EXTRA.get((m, D), ()))))
    b = query_irredundancy_scan(m, D, r2, seed=2, only=left, circ=circ)
    return {"gates": a["gates"], "not_gates": a["not_gates"], "lanes1": a["lanes"], "left1": len(left), "lanes2": b["lanes"],
            "left2": len(b["findings"]), "unrefuted": [g for g, _ in b["findings"]]}
# ----------------------------------------------------------------------------- circuit builder
class SACircuit:
    """Same conventions as checkers/reference_circuits.py: a gate is ("g", table, a, b), table bit (2x + y) is
    f(x, y); constants fold, single-argument tables reduce to wires, identical gates merge.  Negations are carried
    as literal polarities by the callers and absorbed into truth tables, so this circuit never contains a NOT."""

    def __init__(self):
        self.nodes = []
        self.memo = {}
        self.inputs = []

    def input(self):
        self.nodes.append(("in",))
        self.inputs.append(len(self.nodes) - 1)
        return len(self.nodes) - 1

    def gate(self, table, a, b):
        assert a >= 0 and b >= 0 and a != b, "builder never feeds constants or equal wires"
        if a > b:
            a, b = b, a
            table = sum(((table >> (2 * y + x)) & 1) << (2 * x + y) for x in (0, 1) for y in (0, 1))
        assert table not in (0, 15, 0b1100, 0b0011, 0b1010, 0b0101), "degenerate table"
        key = ("g", table, a, b)
        if key not in self.memo:
            self.nodes.append(key)
            self.memo[key] = len(self.nodes) - 1
        return self.memo[key]

    def size(self, outputs):
        seen, stack = set(), [o for o in outputs if o >= 0]
        while stack:
            v = stack.pop()
            if v in seen:
                continue
            seen.add(v)
            nd = self.nodes[v]
            if nd[0] == "g":
                stack += [u for u in nd[2:] if u >= 0]
        return sum(1 for v in seen if self.nodes[v][0] == "g")


def sa_lit_and(c, la, lb):
    """AND of two literals (wire, neg): one gate whose table absorbs both polarities."""
    (a, na), (b, nb) = la, lb
    table = 0
    for x in (0, 1):
        for y in (0, 1):
            if (x ^ na) & (y ^ nb):
                table |= 1 << (2 * x + y)
    return (c.gate(table, a, b), 0)


def sa_AND(c, a, b):
    return c.gate(0b1000, a, b)


def sa_OR(c, a, b):
    return c.gate(0b1110, a, b)


def sa_XOR(c, a, b):
    return c.gate(0b0110, a, b)


def sa_MUX(c, s, a, b):
    """s ? b : a  =  a XOR (s AND (a XOR b)): 3 gates."""
    return sa_XOR(c, a, sa_AND(c, s, sa_XOR(c, a, b)))


# ----------------------------------------------------------------------------- closed forms
@lru_cache(maxsize=None)
def sa_dec(b):
    """Gates of decoder(b): one-hot of b index bits (b = 1: two literals, no gate)."""
    if b <= 1:
        return 0
    return (1 << b) + sa_dec((b + 1) // 2) + sa_dec(b // 2)


def sa_geometry(n0, b):
    if not (n0 >= 3 and b >= 1 and (1 << b) < n0):
        raise ValueError("needs n0 >= 3, b >= 1, 2^b < n0")
    G = 1 << b
    K = -(-n0 // G)
    r = n0 - (K - 1) * G
    return G, K, r


def split_GR(n0, b):
    G, K, r = sa_geometry(n0, b)
    return sa_dec(b) + (K - 1) * (2 * G - 1) + (2 * r - 1 if r >= 2 else 0) + 3 * (K - 1)


def sa_index_width(n0):
    return max(1, (n0 - 1).bit_length())


# ----------------------------------------------------------------------------- the reconstruction circuit
def sa_decoder(c, bits):
    """One-hot literals e_k = [bits == k], k in [0, 2^len(bits)), bits LSB first.
    len 1: literals (bit, neg=1) and (bit, neg=0).  len >= 2: split into the low ceil(len/2) bits and the
    high floor(len/2) bits, decode both recursively, and AND every pair (one gate each, polarities absorbed)."""
    if len(bits) == 1:
        return [(bits[0], 1), (bits[0], 0)]
    h = (len(bits) + 1) // 2
    lo = sa_decoder(c, bits[:h])
    hi = sa_decoder(c, bits[h:])
    return [sa_lit_and(c, lo[k & ((1 << h) - 1)], hi[k >> h]) for k in range(1 << len(bits))]


def sa_mux_tree(c, items, sel):
    """Tree of 2-way multiplexers over `items` (wires) by the binary index `sel` (LSB first), pairing (2a, 2a+1)
    at each level and passing an odd last item up unchanged (same shape as reference build_mux_tree)."""
    level = 0
    while len(items) > 1:
        nxt = [sa_MUX(c, sel[level], items[a], items[a + 1]) for a in range(0, len(items) - 1, 2)]
        if len(items) % 2:
            nxt.append(items[-1])
        items, level = nxt, level + 1
    return items[0]


def build_split_reconstruct(n0, b):
    """Client reconstruction circuit.  Inputs: index i (sa_index_width(n0) wires, LSB first), answer a1 (h1 wires) and
    answer a2 (h2 wires); x = a1 || a2.  Output: x_i.  Returns (circuit, idx_wires, data_wires, output)."""
    G, K, r = sa_geometry(n0, b)
    c = SACircuit()
    ell = sa_index_width(n0)
    idx = [c.input() for _ in range(ell)]
    data = [c.input() for _ in range(n0)]          # a1 followed by a2: data[t] = x_t
    e = sa_decoder(c, idx[:b])                        # e_k = [i mod 2^b == k]
    y = []
    for g in range(K):
        size_g = G if g < K - 1 else r
        if size_g == 1:                            # last group of one bit: selected only when i mod 2^b == 0
            y.append(data[g * G])
            continue
        terms = [sa_lit_and(c, e[k], (data[g * G + k], 0))[0] for k in range(size_g)]
        acc = terms[0]
        for t in terms[1:]:
            acc = sa_OR(c, acc, t)
        y.append(acc)
    out = sa_mux_tree(c, y, idx[b:])                  # select y_{floor(i / 2^b)}
    return c, idx, data, out


# ----------------------------------------------------------------------------- small-case test (rules section 8.5)
def _sa_eval_sliced(c, values, out, mask):
    val = dict(values)
    for v, nd in enumerate(c.nodes):
        if nd[0] == "g":
            t, a, b = nd[1], val[nd[2]], val[nd[3]]
            r = 0
            if t & 1: r |= ~a & ~b
            if t & 2: r |= ~a & b
            if t & 4: r |= a & ~b
            if t & 8: r |= a & b
            val[v] = r & mask
    return val[out]


def _sa_eval_node(nd, val, mask):
    t, a, b = nd[1], val[nd[2]], val[nd[3]]
    r = 0
    if t & 1: r |= ~a & ~b
    if t & 2: r |= ~a & b
    if t & 4: r |= a & ~b
    if t & 8: r |= a & b
    return r & mask


def split_check_exhaustive(n0, b):
    """Every index i < n0 and every database x in {0,1}^n0 (bit-sliced over all 2^n0 databases)."""
    c, idx, data, out = build_split_reconstruct(n0, b)
    assert c.size([out]) == split_GR(n0, b), ("size", n0, b, c.size([out]), split_GR(n0, b))
    nx = 1 << n0
    mask = (1 << nx) - 1
    # column for data bit t: bit X of the column is bit t of database X
    cols = []
    for t in range(n0):
        blk = ((1 << (1 << t)) - 1) << (1 << t)     # pattern of period 2^(t+1): ones in the upper half
        col, period = 0, 1 << (t + 1)
        for start in range(0, nx, period):
            col |= blk << start
        cols.append(col & mask)
    checked = 0
    for i in range(n0):
        values = {w_: (mask if (i >> p) & 1 else 0) for p, w_ in enumerate(idx)}
        values.update({w_: cols[t] for t, w_ in enumerate(data)})
        assert _sa_eval_sliced(c, values, out, mask) == cols[i], ("value", n0, b, i)
        checked += nx
    return checked


def split_check_random(n0, b, trials, seed):
    """Larger cases: the built circuit's size equals the closed form, and on every index i < n0 it outputs x_i for
    `trials` pseudo-random databases evaluated in parallel (plus the all-zero and all-one databases)."""
    c, idx, data, out = build_split_reconstruct(n0, b)
    assert c.size([out]) == split_GR(n0, b), ("size", n0, b)
    h = seed
    lanes = trials + 2
    mask = (1 << lanes) - 1
    cols = []
    for t in range(n0):
        h = (h * 6364136223846793005 + 1442695040888963407) & ((1 << 64) - 1)
        rnd = 0
        for _ in range((trials + 63) // 64):
            h = (h * 6364136223846793005 + 1442695040888963407) & ((1 << 64) - 1)
            rnd = (rnd << 64) | (h ^ (h >> 29))
        cols.append(((rnd & ((1 << trials) - 1)) << 2) | 0b10)   # lane 0: all-zero db, lane 1: all-one db
    checked = 0
    for i in range(n0):
        values = {w_: (mask if (i >> p) & 1 else 0) for p, w_ in enumerate(idx)}
        values.update({w_: cols[t] for t, w_ in enumerate(data)})
        assert _sa_eval_sliced(c, values, out, mask) == cols[i], ("value", n0, b, i)
        checked += lanes
    return checked


SPLIT_EXHAUSTIVE = [(n0, b) for n0 in range(3, 15) for b in range(1, 5) if (1 << b) < n0]
SPLIT_RANDOM = [(n0, b) for n0 in (33, 64, 65, 97, 130, 257, 300, 513, 1000, 1025) for b in (1, 2, 3, 4, 5, 6)
                if (1 << b) < n0]


def split_small_case_test():
    checked = 0
    for n0, b in SPLIT_EXHAUSTIVE:
        checked += split_check_exhaustive(n0, b)
    for n0, b in SPLIT_RANDOM:
        checked += split_check_random(n0, b, 64, n0 * 1000 + b)
    # closed form of dec(b) against the built decoder for every b <= 16.  This covers every b of the tests and
    # every sub-decoder width reached by the recursion of the listed point's b = 22 (22 -> 11, 11 -> 6 + 5,
    # 6 -> 3 + 3, 5 -> 3 + 2, 3 -> 2 + 1, 2 -> 1 + 1); the top level of decoder(22) is the same code path
    # (2^22 AND gates on pairs of 11-bit one-hot outputs), not built here to stay within the 512 MB sandbox.
    for b in range(1, 17):
        c = SACircuit()
        bits = [c.input() for _ in range(b)]
        e = sa_decoder(c, bits)
        assert c.size([u for u, _ in e]) == sa_dec(b), ("dec", b)
        if b <= 12:                                 # every input value v < 2^b, one lane per value
            lanes = 1 << b
            mask = (1 << lanes) - 1
            vals = {bits[p]: sum(1 << v for v in range(lanes) if (v >> p) & 1) for p in range(b)}
            full = dict(vals)
            for v_, nd in enumerate(c.nodes):
                if nd[0] == "g":
                    full[v_] = _sa_eval_node(nd, full, mask)
            for k, (u, ng) in enumerate(e):
                got = full[u] ^ (mask if ng else 0)
                assert got == 1 << k, ("dec value", b, k)
    # listed points: same closed form, and per-server values as stated in proof.md
    for p in native_points():
        if p["family"] != "split-download":
            continue
        n0, b = p["params"]["n0"], p["params"]["b"]
        assert p["GR"] == split_GR(n0, b)
        assert sum(s["S"] for s in p["servers"]) == n0
    return checked



# =====================================================================================================================
# Part C. Half-storage finite differences (FDH), proof.md Part II.
#   m odd, m >= 7;  D = tau = (m + 1)/2;  D' = m - D = (m - 1)/2;  r1 = floor((D - 1)/2), r2 = D - 1 - r1.
# =====================================================================================================================

def fdh_params(m):
    if m < 7 or m % 2 != 1:
        raise ValueError("FDH needs odd m >= 7")
    D = (m + 1) // 2
    r1 = (D - 1) // 2
    return D, m - D, r1, D - 1 - r1


def psi(y, m):
    """Address of the point y (bit p of the integer y is y_p): psi(y)_p = y_p XOR NOT y_{m-1}, p < m - 1."""
    low = y & ((1 << (m - 1)) - 1)
    return low if (y >> (m - 1)) & 1 else low ^ ((1 << (m - 1)) - 1)


def ball(m, r):
    """The sets E of [m] with |E| <= r as sorted tuples, in the fixed order: by size, then lexicographically."""
    out = []
    for s in range(r + 1):
        out.extend(combinations(range(m), s))
    return out


class LCircuit:
    """Literal-based builder for the FDH reconstruction circuit.  A literal is (wire, neg); the constants are
    LZERO = (-1, 0) and LONE = (-1, 1).  A gate is ("g", table, a, b) with table bit (2x + y) = f(x, y) on the
    *wire* values; literal polarities are absorbed into the table.  Constants fold, tables that depend on one
    argument reduce to a literal, equal or complementary arguments reduce, identical gates merge.  The circuit
    never contains a NOT node."""

    def __init__(self):
        self.nodes = []
        self.memo = {}
        self.inputs = []

    def input(self):
        self.nodes.append(("in",))
        self.inputs.append(len(self.nodes) - 1)
        return (len(self.nodes) - 1, 0)

    def gate(self, table, la, lb):
        f = lambda x, y: (table >> (2 * x + y)) & 1
        (a, na), (b, nb) = la, lb
        if a < 0 and b < 0:
            return LONE if f(na, nb) else LZERO
        if a < 0 or b < 0:                              # one constant argument
            if a < 0:
                g0, g1 = f(na, 0 ^ nb), f(na, 1 ^ nb); wv = b
            else:
                g0, g1 = f(0 ^ na, nb), f(1 ^ na, nb); wv = a
            if g0 == g1:
                return LONE if g0 else LZERO
            return (wv, 0) if (g0, g1) == (0, 1) else (wv, 1)
        if a == b:                                      # same wire, possibly complementary literals
            g0, g1 = f(0 ^ na, 0 ^ nb), f(1 ^ na, 1 ^ nb)
            if g0 == g1:
                return LONE if g0 else LZERO
            return (a, 0) if (g0, g1) == (0, 1) else (a, 1)
        t = 0                                           # absorb the polarities
        for x in (0, 1):
            for y in (0, 1):
                if f(x ^ na, y ^ nb):
                    t |= 1 << (2 * x + y)
        if a > b:
            a, b = b, a
            t = sum(((t >> (2 * y + x)) & 1) << (2 * x + y) for x in (0, 1) for y in (0, 1))
        if t in (0, 15):
            return LONE if t else LZERO
        if t in (0b1100, 0b0011):
            return (a, 0 if t == 0b1100 else 1)
        if t in (0b1010, 0b0101):
            return (b, 0 if t == 0b1010 else 1)
        key = ("g", t, a, b)
        if key not in self.memo:
            self.nodes.append(key)
            self.memo[key] = len(self.nodes) - 1
        return (self.memo[key], 0)

    def AND(self, a, b): return self.gate(0b1000, a, b)
    def OR(self, a, b): return self.gate(0b1110, a, b)
    def XOR(self, a, b): return self.gate(0b0110, a, b)

    def MUX(self, s, a, b):
        return self.XOR(a, self.AND(s, self.XOR(a, b)))

    def size(self, outputs):
        seen, stack = set(), [o for o, _ in outputs if o >= 0]
        while stack:
            v = stack.pop()
            if v in seen:
                continue
            seen.add(v)
            nd = self.nodes[v]
            if nd[0] == "g":
                stack += [u for u in nd[2:] if u >= 0]
        return sum(1 for v in seen if self.nodes[v][0] == "g")

    def eval_sliced(self, values, mask):
        """values: {input wire: bit-sliced int} (inputs not given are 0).  Returns literal -> bit-sliced value."""
        val = {i: 0 for i in self.inputs}
        val.update(values)
        for v, nd in enumerate(self.nodes):
            if nd[0] == "g":
                val[v] = _slice(nd[1], val[nd[2]], val[nd[3]], mask)
        def get(l):
            wv, ng = l
            if wv < 0:
                return mask if ng else 0
            return val[wv] ^ (mask if ng else 0)
        return get


LZERO, LONE = (-1, 0), (-1, 1)


def lneg(l):
    return (l[0], l[1] ^ 1)


def build_therm(c, u, klo, khi):
    """Thermometer [sum_p u_p >= k] for k in [klo, khi] (u: list of m literals), by the prefix recursion
    T_{t+1,k} = T_{t,k} OR (T_{t,k-1} AND u_t) with T_{t,k} = 1 for k <= 0 and 0 for k > t, computing at prefix
    length t only the k with max(1, klo - (m - t)) <= k <= min(khi, t)."""
    m = len(u)
    T = {}

    def get(Tt, t, k):
        if k <= 0:
            return LONE
        if k > t:
            return LZERO
        return Tt[k]

    for t in range(m):
        nt = {}
        for k in range(max(1, klo - (m - t - 1)), min(khi, t + 1) + 1):
            nt[k] = c.OR(get(T, t, k), c.AND(get(T, t, k - 1), u[t]))
        T = nt
    return {k: T[k] for k in range(klo, khi + 1)}


def therm_closed(m, klo, khi):
    """Closed form of the gate count of build_therm (proof.md II.4.4, Lemma II.4): the cells (t, k), 1 <= t <= m,
    max(1, klo - (m - t)) <= k <= min(khi, t), cost 0 if t = 1, 1 if t >= 2 and k in {1, t}, and 2 otherwise."""
    tot = 0
    for t in range(2, m + 1):
        for k in range(max(1, klo - (m - t)), min(khi, t) + 1):
            tot += 1 if (k == 1 or k == t) else 2
    return tot


def therm_count(m, klo, khi):
    """Test helper: build build_therm on m generic input literals and count its gates (compared with
    therm_closed by the small-case test)."""
    c = LCircuit()
    u = [c.input() for _ in range(m)]
    th = build_therm(c, u, klo, khi)
    return c.size(list(th.values()))


def tree_count(m, r):
    """Gates of the window tree of one server (proof.md II.4.4 step 3), closed form: every node E != {} with
    |E| = e and max E = l has window radius rho = min(r - e, m - 1 - l) and 2 (2 rho + 1) gates."""
    tot = 0
    for e in range(1, r + 1):
        for l in range(e - 1, m):
            tot += comb(l, e - 1) * 2 * (2 * min(r - e, m - 1 - l) + 1)
    return tot


def build_fdh_reconstruct(m, w, annotate=False):
    """The FDH reconstruction circuit (proof.md II.4.4) for block width w (a power of two).
    Inputs: v' (m), z (m), q2 (m), copy index c (log2 w), answer 1 (|ball(m, r1)| blocks of w), answer 2
    (|ball(m, r2)| blocks of w).  Output: one literal.  Returns (circuit, dict of input literals, output literal,
    dict of masks per server)."""
    D, Dp, r1, r2 = fdh_params(m)
    tau = D
    c = LCircuit()
    vp = [c.input() for _ in range(m)]
    z = [c.input() for _ in range(m)]
    q2 = [c.input() for _ in range(m)]
    cw = [c.input() for _ in range((w - 1).bit_length())]
    balls = (ball(m, r1), ball(m, r2))
    ans = [[[c.input() for _ in range(w)] for _E in balls[j]] for j in (0, 1)]
    pi = {(): LONE}
    meta = {}
    for E in balls[1][1:]:
        lit = lneg(vp[E[-1]])                           # [E[-1] in S] = NOT v'_{E[-1]}
        pi[E] = lit if len(E) == 1 else c.AND(pi[E[:-1]], lit)
        if len(E) > 1:
            meta[pi[E][0]] = ("pi", 0, sum(1 << p for p in E), None, pi[E[:-1]], lneg(lit))
    masks = []
    for j, r in ((0, r1), (1, r2)):
        u = [lneg(z[p]) for p in range(m)] if j == 0 else [q2[p] for p in range(m)]
        n_before = len(c.nodes)
        g = {(): build_therm(c, u, tau - r, tau + r)}
        for v in range(n_before, len(c.nodes)):
            if c.nodes[v][0] == "g":
                meta[v] = ("therm", j + 1, v - n_before + m, None, n_before)   # node index in FDHMaskModel's thermometer
        for E in balls[j][1:]:
            P, p = E[:-1], E[-1]
            rho = min(r - len(E), m - 1 - p)
            nu = lneg(u[p])
            Em = sum(1 << q for q in E)
            g[E] = {}
            for k in range(tau - rho, tau + rho + 1):
                a = c.AND(nu, g[P][k - 1])
                g[E][k] = c.OR(a, g[P][k + 1])
                meta[a[0]] = ("and", j + 1, Em, k, u[p], g[P][k - 1])
                meta[g[E][k][0]] = ("or", j + 1, Em, k, a, g[P][k + 1])
        mk = {}
        for E in balls[j]:
            if E == ():
                mk[E] = g[E][tau]
            else:
                mk[E] = c.AND(pi[E], g[E][tau])
                meta[mk[E][0]] = ("mask", j + 1, sum(1 << q for q in E), None, pi[E], g[E][tau])
        masks.append(mk)
    acc = [None] * w
    for j in (0, 1):
        for idx, E in enumerate(balls[j]):
            for bpos in range(w):
                t = c.AND(masks[j][E], ans[j][idx][bpos])
                acc[bpos] = t if acc[bpos] is None else c.XOR(acc[bpos], t)
    items, level = acc, 0
    while len(items) > 1:
        nxt = [c.MUX(cw[level], items[a], items[a + 1]) for a in range(0, len(items) - 1, 2)]
        if len(items) % 2:
            nxt.append(items[-1])
        items, level = nxt, level + 1
    inputs = dict(vp=vp, z=z, q2=q2, cw=cw, ans=ans)
    if annotate:
        return c, inputs, items[0], masks, meta
    return c, inputs, items[0], masks


def fdh_GR(m, w=W):
    """Closed form of the reconstruction gate count (proof.md II.4.4)."""
    D, Dp, r1, r2 = fdh_params(m)
    tau = D
    tot = sum(comb(m, s) for s in range(2, r2 + 1))                     # predicates pi_E, |E| >= 2
    for r in (r1, r2):
        tot += therm_closed(m, tau - r, tau + r) + tree_count(m, r) + (V(m, r) - 1)
    V1, V2 = V(m, r1), V(m, r2)
    return tot + w * (V1 + V2) + w * (V1 + V2 - 1) + 3 * (w - 1)


def fdh_point(m, w=W):
    D, Dp, r1, r2 = fdh_params(m)
    servers = []
    for r in (r1, r2):
        R = V(m, r)
        servers.append(dict(S=w * 2 ** (m - 1), R=R, B=R, U=w * R, GA=2 * (m - 1), GP=w * Z(m, D),
                            Cq=m, Ca=w * R))
    return dict(family="fd-half", variant="fdh-psi-4KiB", params=dict(m=m, D=D, Dp=Dp, r1=r1, r2=r2, k=w),
                n0=w * comb(m, D), servers=servers, GQ=QC(m, Dp), GR=fdh_GR(m, w), kc="perfect", kp="perfect")


# ------------------------------------------------------------------------- FDH small-case tests
def fdh_f_table(m, D, coeffs):
    """f(y) for every y in {0,1}^m from the coefficients {T (bitmask, |T| = D): w-bit int} (direct definition)."""
    tab = [0] * (1 << m)
    for y in range(1 << m):
        acc = 0
        for T, a in coeffs.items():
            if T & y == T:
                acc ^= a
        tab[y] = acc
    return tab


def fdh_check_layout(m):
    """psi is a bijection from H = {|y| >= tau} onto {0,1}^(m-1); psi(y) = psi(~y); the server's address literals
    (t_p = q_p XOR q_{m-1}; bit p of read E is NOT t_p if [p in E] = [m-1 in E], else t_p) equal psi(q XOR 1_E);
    the reads of one server have distinct addresses for every q."""
    D, Dp, r1, r2 = fdh_params(m)
    full = (1 << m) - 1
    H = [y for y in range(1 << m) if bin(y).count("1") >= D]
    assert sorted(psi(y, m) for y in H) == list(range(1 << (m - 1))), ("psi bijection", m)
    for y in range(1 << m):
        assert psi(y, m) == psi(y ^ full, m)
    for r in (r1, r2):
        B = ball(m, r)
        for q in range(1 << m):
            addrs = []
            for E in B:
                e = sum(1 << p for p in E)
                bits = 0
                for p in range(m - 1):
                    tp = ((q >> p) ^ (q >> (m - 1))) & 1
                    same = ((e >> p) & 1) == ((e >> (m - 1)) & 1)
                    bits |= ((tp ^ 1) if same else tp) << p
                assert bits == psi(q ^ e, m), ("addr", m, q, E)
                addrs.append(bits)
            assert len(set(addrs)) == len(addrs), ("dup read", m, q)
    return len(H)


def fdh_check_preprocess(m, trials=3, seed=1):
    """Build the subset zeta transform from the degree-D layer (proof.md II.4.1) with constant folding and
    merging, check that it has exactly Z(m, D) gates feeding the stored values f(y), y in H, and that it computes
    f on random coefficient vectors."""
    D = (m + 1) // 2
    c = LCircuit()
    Ts = [T for T in range(1 << m) if bin(T).count("1") == D]
    F = [LZERO] * (1 << m)
    inw = {}
    for T in Ts:
        F[T] = c.input()
        inw[T] = F[T][0]
    for p in range(m):
        for y in range(1 << m):
            if (y >> p) & 1:
                F[y] = c.XOR(F[y], F[y ^ (1 << p)])
    outs = [F[y] for y in range(1 << m) if bin(y).count("1") >= D]
    assert c.size(outs) == Z(m, D), ("Z", m, c.size(outs), Z(m, D))
    assert all(F[y] == LZERO for y in range(1 << m) if bin(y).count("1") < D)
    h = seed
    lanes = 64
    mask = (1 << lanes) - 1
    vals, coeffs = {}, {}
    for T in Ts:
        h = (h * 6364136223846793005 + 1442695040888963407) & ((1 << 64) - 1)
        vals[inw[T]] = h & mask
        coeffs[T] = h & mask
    get = c.eval_sliced(vals, mask)
    tab = fdh_f_table(m, D, coeffs)
    for y in range(1 << m):
        if bin(y).count("1") >= D:
            assert get(F[y]) == tab[y], ("zeta value", m, y)
    return c.size(outs)


def fdh_f_table_fast(m, D, coeffs):
    """Same table by the subset zeta transform on integers (test helper for larger m)."""
    tab = [0] * (1 << m)
    for T, a in coeffs.items():
        tab[T] = a
    for p in range(m):
        bit = 1 << p
        for y in range(1 << m):
            if y & bit:
                tab[y] ^= tab[y ^ bit]
    return tab


def _cols_for(values_list, m):
    """Bit-sliced columns: values_list[lane] is an m-bit integer; returns m ints (bit lane of column p = bit p)."""
    cols = [0] * m
    for lane, v in enumerate(values_list):
        for p in range(m):
            if (v >> p) & 1:
                cols[p] |= 1 << lane
    return cols


def fdh_check_masks(m):
    """Exhaustive over every rank s < C(m, D') and every mask z: the circuit's masks equal
    pi'_E = [E subset S] * [point in H] for both servers (point = ~z XOR 1_E for server 1, q2 XOR 1_E for server 2)."""
    D, Dp, r1, r2 = fdh_params(m)
    c, inp, out, masks = build_fdh_reconstruct(m, 1)
    subsets = colex_subsets(m, Dp)
    lanes = 1 << m
    mask = (1 << lanes) - 1
    zc = _cols_for(list(range(lanes)), m)
    full = (1 << m) - 1
    checked = 0
    for s, Sp in enumerate(subsets):
        vbits = sum(1 << p for p in Sp)
        S = full ^ vbits
        vals = {}
        for p in range(m):
            vals[inp["vp"][p][0]] = mask if (vbits >> p) & 1 else 0
            vals[inp["z"][p][0]] = zc[p]
            vals[inp["q2"][p][0]] = zc[p] ^ (mask if (vbits >> p) & 1 else 0)
        get = c.eval_sliced(vals, mask)
        for j in (0, 1):
            for E, lit in masks[j].items():
                e = sum(1 << p for p in E)
                got = get(lit)
                want = 0
                if e & S == e:
                    for zz in range(lanes):
                        base = (zz ^ full) if j == 0 else (zz ^ vbits)
                        if bin(base ^ e).count("1") >= D:
                            want |= 1 << zz
                assert got == want, ("mask", m, s, j, E)
                checked += lanes
    return checked


def fdh_check_end_to_end(m, w, samples=None, seed=7):
    """Simulate the whole protocol for block width w: preprocessing (stored blocks at psi(y), y in H), the query
    circuit build_query_clean(m, D') of Part A2' (q1 = z, q2 = z XOR v'), both servers' reads at psi(q_j XOR 1_E), and the
    reconstruction circuit; check the output against x_i on 64 random databases (bit-sliced), for every
    (s, z, c) or for `samples` pseudo-random ones."""
    D, Dp, r1, r2 = fdh_params(m)
    full = (1 << m) - 1
    lanes = 64
    lm = (1 << lanes) - 1
    h = seed
    Ts = [T for T in range(1 << m) if bin(T).count("1") == D]
    subsets = colex_subsets(m, Dp)
    # database: for each copy c < w and each D-set T, a 64-lane value (one random database per lane)
    coeff = {}
    for T in Ts:
        for cc in range(w):
            h = (h * 6364136223846793005 + 1442695040888963407) & ((1 << 64) - 1)
            coeff[(T, cc)] = h & lm
    ftab = {}
    for cc in range(w):
        tab = (fdh_f_table if m <= 11 else fdh_f_table_fast)(m, D, {T: coeff[(T, cc)] for T in Ts})
        ftab[cc] = tab
    stored = {}
    for y in range(1 << m):
        if bin(y).count("1") >= D:
            stored[psi(y, m)] = [ftab[cc][y] for cc in range(w)]
    assert len(stored) == 1 << (m - 1)
    qc, qs, qz, qv, qq2 = build_query_clean(m, Dp)
    rc, inp, out, _ = build_fdh_reconstruct(m, w)
    balls = (ball(m, r1), ball(m, r2))
    if samples is None:
        cases = [(s, zz, cc) for s in range(len(subsets)) for zz in range(1 << m) for cc in range(w)]
    else:
        cases = []
        for _ in range(samples):
            h = (h * 6364136223846793005 + 1442695040888963407) & ((1 << 64) - 1)
            cases.append(((h >> 3) % len(subsets), (h >> 23) & full, (h >> 50) % w))
    for s, zz, cc in cases:
        # query circuit (Part A), evaluated on one input
        vals = [(s >> bi) & 1 for bi in range(len(qs))] + [(zz >> p) & 1 for p in range(m)]
        res = qc.evaluate(vals, qv + qq2)
        vbits = sum(res[p] << p for p in range(m))
        q2 = sum(res[m + p] << p for p in range(m))
        assert vbits == sum(1 << p for p in subsets[s]) and q2 == zz ^ vbits
        S = full ^ vbits
        qs_ = (zz, q2)
        values = {}
        for p in range(m):
            values[inp["vp"][p][0]] = lm if (vbits >> p) & 1 else 0
            values[inp["z"][p][0]] = lm if (zz >> p) & 1 else 0
            values[inp["q2"][p][0]] = lm if (q2 >> p) & 1 else 0
        for bi, l in enumerate(inp["cw"]):
            values[l[0]] = lm if (cc >> bi) & 1 else 0
        for j in (0, 1):
            for idx, E in enumerate(balls[j]):
                e = sum(1 << p for p in E)
                blk = stored[psi(qs_[j] ^ e, m)]
                for bpos in range(w):
                    values[inp["ans"][j][idx][bpos][0]] = blk[bpos]
        get = rc.eval_sliced(values, lm)
        assert get(out) == coeff[(S, cc)], ("end-to-end", m, w, s, zz, cc)
    return len(cases) * lanes


def fdh_small_case_test():
    checked = 0
    for m in (7, 9, 11):
        fdh_check_layout(m)
        fdh_check_preprocess(m)
    for m, ws in ((7, (1, 2, 4)), (9, (1, 2, 4)), (11, (1, 2)), (13, (1,)), (15, (1,))):
        for w in ws:
            c, inp, out, _ = build_fdh_reconstruct(m, w)
            assert c.size([out]) == fdh_GR(m, w), ("GR", m, w, c.size([out]), fdh_GR(m, w))
    for m in (7, 9, 11):
        checked += fdh_check_masks(m)
    checked += fdh_check_end_to_end(7, 2)
    checked += fdh_check_end_to_end(9, 2, samples=300)
    checked += fdh_check_end_to_end(11, 2, samples=200)
    checked += fdh_check_end_to_end(13, 1, samples=40)
    # thermometer closed form against the built thermometer, for every m <= 40 and every window, including the
    # windows [tau - r_j, tau + r_j] of the listed points (m = 23, 27, 31)
    for m in range(3, 41):
        for klo in range(1, m + 1):
            for khi in range(klo, m + 1):
                assert therm_closed(m, klo, khi) == therm_count(m, klo, khi), ("therm", m, klo, khi)
    # tree closed form against a direct enumeration of the nodes of ball(m, r) for small m
    for m in range(3, 16):
        for r in range(1, (m + 1) // 2 + 1):
            direct = sum(2 * (2 * min(r - len(E), m - 1 - E[-1]) + 1) for E in ball(m, r)[1:])
            assert direct == tree_count(m, r), ("tree", m, r)
    return checked
# =====================================================================================================================
# Part E. Output-level irredundancy (rules section 5, kind 3) of the FDH mask logic at the listed instances
# (proof.md II.5).  Applies to the instances with r1 = r2 = r = (D - 1)/2 (odd D), which are the listed ones.
#
# A single-gate fault is a gate of the mask logic (thermometer, window tree, predicates, mask ANDs) replaced by one of
# {0, 1, a, not a, b, not b} (a, b: its input wires).  `FDHMaskModel.changed_blocks` computes, for one execution
# (server base u = p_1, coefficient set S), the set of blocks (j, E) whose mask differs from the correct mask.  The
# client output then changes by the XOR of the stored blocks of these (j, E) (proof.md II.5, Lemma II.8); on the
# database whose only non-zero coefficient is a^c_T the change is the parity of the number of changed blocks whose
# stored point contains T.  A witness (u, S, T) with odd parity therefore shows that the fault changes the output on
# an execution.  `fdh_padding_certificate(m)` checks one witness for each fault class at the listed m; a class is
# (gate type, |E|, max E, k, replacement), and every gate of a class has a witness by the permutation argument of
# proof.md II.5 (Lemma II.9).  `fdh_padding_model_test` checks the model against the built circuit at small m.
# =====================================================================================================================
REPLS = ("0", "1", "a", "na", "b", "nb")


def _repl(rp, a, b):
    return {"0": 0, "1": 1, "a": a, "na": 1 - a, "b": b, "nb": 1 - b}[rp]


def _pcnt(x):
    return bin(x).count("1")


class FDHMaskModel:
    """Exact local model of the FDH mask logic of build_fdh_reconstruct for odd D (r1 = r2 = r)."""

    def __init__(self, m):
        D, Dp, r1, r2 = fdh_params(m)
        assert r1 == r2, "model is for odd D"
        self.m, self.tau, self.r, self.full = m, D, r1, (1 << m) - 1
        c = LCircuit()
        self.tin = [c.input() for _ in range(m)]
        self.root = build_therm(c, self.tin, D - r1, D + r1)        # k -> literal (the root window of the tree)
        self.tc = c
        live = set()
        stack = [l[0] for l in self.root.values() if l[0] >= 0]
        while stack:
            v = stack.pop()
            if v in live or c.nodes[v][0] != "g":
                continue
            live.add(v)
            stack += [c.nodes[v][2], c.nodes[v][3]]
        self.tgates = sorted(live)
        assert len(self.tgates) == therm_closed(m, D - r1, D + r1)

    # -- true values ---------------------------------------------------------------------------------------------
    def rho(self, e, l):
        return self.r if e == 0 else min(self.r - e, self.m - 1 - l)

    def tv(self, u, E, k):
        """True value of g_{E,k} = [|u xor 1_E| >= k]."""
        return 1 if _pcnt(u ^ E) >= k else 0

    def therm_eval(self, u, fault=None):
        """Root window {k: value} of the built thermometer on base u, with an optional (node, replacement) fault."""
        c = self.tc
        val = {}
        for p, l in enumerate(self.tin):
            val[l[0]] = (u >> p) & 1
        for i, nd in enumerate(c.nodes):
            if nd[0] == "g":
                a, b = val[nd[2]], val[nd[3]]
                v = (nd[1] >> (2 * a + b)) & 1
                if fault is not None and fault[0] == i:
                    v = _repl(fault[1], a, b)
                val[i] = v
        return {k: val[l[0]] ^ l[1] for k, l in self.root.items()}

    # -- fault propagation in one server's window tree (only nodes inside S matter: other masks are 0 by pi) ------
    def _propagate(self, u, S, E, G, out):
        """G: faulty window {k: value} of node E (E subset of S).  Appends E's changed mask and recurses."""
        tau, m = self.tau, self.m
        self.work = getattr(self, "work", 0) + 1
        if G.get(tau, self.tv(u, E, tau)) != self.tv(u, E, tau):
            out.append(E)
        e = _pcnt(E)
        if e >= self.r:
            return
        l = E.bit_length() - 1
        for l2 in range(l + 1, m):
            if not (S >> l2) & 1:
                continue
            C = E | (1 << l2)
            rc = self.rho(e + 1, l2)
            nu = 1 - ((u >> l2) & 1)
            H = {}
            dev = False
            for k in range(tau - rc, tau + rc + 1):
                v = (nu & G[k - 1]) | G[k + 1]
                H[k] = v
                if v != self.tv(u, C, k):
                    dev = True
            if dev:
                self._propagate(u, S, C, H, out)

    def window(self, u, E):
        e = _pcnt(E)
        rr = self.rho(e, E.bit_length() - 1)
        return {k: self.tv(u, E, k) for k in range(self.tau - rr, self.tau + rr + 1)}

    def changed_blocks(self, fault, u, S):
        """Blocks (j, E) whose mask changes under `fault` on the execution (p_1 = u, coefficient set S).
        fault = (kind, E, k, repl) with kind in {'and', 'or', 'mask', 'pi'} (k ignored for mask/pi), or
        ('therm', node, None, repl).  Tree, mask and thermometer faults are faults of server 1's logic (the model of
        server 2's logic is the same with base p_2 = u xor 1_S)."""
        kind, E0, k0, rp = fault
        tau = self.tau
        out = []
        if kind == "therm":
            G = self.therm_eval(u, (E0, rp))
            self._propagate(u, S, 0, G, out)
            return [(1, E) for E in out]
        if kind in ("and", "or"):
            if E0 & ~S:
                return []
            l = E0.bit_length() - 1
            P = E0 & ~(1 << l)
            ul = (u >> l) & 1
            gm, gp = self.tv(u, P, k0 - 1), self.tv(u, P, k0 + 1)
            if kind == "and":
                av = _repl(rp, ul, gm)                  # AND(not u_l, g_{P,k-1}): inputs u_l, g_{P,k-1}
                gv = av | gp
            else:
                at = (1 - ul) & gm                      # OR(a_{E,k}, g_{P,k+1})
                gv = _repl(rp, at, gp)
            G = self.window(u, E0)
            G[k0] = gv
            self._propagate(u, S, E0, G, out)
            return [(1, E) for E in out]
        if kind == "mask":
            pi = 1 if not (E0 & ~S) else 0
            g = self.tv(u, E0, tau)
            true = pi & g
            f = _repl(rp, pi, g)                         # AND(pi_E, g_{E,tau}); a = pi_E, b = g_{E,tau}
            return [(1, E0)] if f != true else []
        if kind == "pi":
            l = E0.bit_length() - 1
            P = E0 & ~(1 << l)
            piP = 1 if not (P & ~S) else 0
            vl = 0 if (S >> l) & 1 else 1                # v'_l = [l not in S]
            pv = _repl(rp, piP, vl)
            res = []
            # pi of the descendants E0 u F (F above l, |E0 u F| <= r): pi'_C = pv AND [F subset of S]
            stack = [(E0, pv)]
            while stack:
                C, pc = stack.pop()
                truepi = 1 if not (C & ~S) else 0
                if pc != truepi:
                    for j, uj in ((1, u), (2, u ^ S)):
                        if self.tv(uj, C, tau):
                            res.append((j, C))
                if pc != truepi and _pcnt(C) < self.r:   # a child C u {l2} deviates only if C does and l2 in S
                    lc = C.bit_length() - 1
                    for l2 in range(lc + 1, self.m):
                        if (S >> l2) & 1:
                            stack.append((C | (1 << l2), pc))
            return res
        raise ValueError(kind)

    def stored_point(self, j, E, u, S):
        uj = u if j == 1 else u ^ S
        y = uj ^ E
        return y if _pcnt(y) >= self.tau else self.full ^ y

    def parity(self, blocks, u, S, T):
        return sum(1 for j, E in blocks if (self.stored_point(j, E, u, S) & T) == T) & 1

    # -- fault classes --------------------------------------------------------------------------------------------
    def canon(self, e, l):
        """Canonical node with |E| = e and max E = l: {0, ..., e - 2} u {l}."""
        return ((1 << (e - 1)) - 1) | (1 << l)

    def classes(self):
        m, r, tau = self.m, self.r, self.tau
        out = []
        for i, node in enumerate(self.tgates):
            for rp in REPLS:
                out.append(("therm", node, None, rp))
        for e in range(1, r + 1):
            for l in range(e - 1, m):
                E = self.canon(e, l)
                rr = self.rho(e, l)
                for k in range(tau - rr, tau + rr + 1):
                    for kind in ("and", "or"):
                        for rp in REPLS:
                            out.append((kind, E, k, rp))
                for rp in REPLS:
                    out.append(("mask", E, None, rp))
                    if e >= 2:
                        out.append(("pi", E, None, rp))
        return out


def _eval_lc(c, values, fault=None):
    """Evaluate an LCircuit on one input (values: input wire -> bit), optional (node, replacement) fault."""
    val = dict(values)
    for i, nd in enumerate(c.nodes):
        if nd[0] == "g":
            a, b = val[nd[2]], val[nd[3]]
            v = (nd[1] >> (2 * a + b)) & 1
            if fault is not None and fault[0] == i:
                v = _repl(fault[1], a, b)
            val[i] = v
        elif i not in val:
            val[i] = 0
    return lambda l: (1 if l[1] else 0) if l[0] < 0 else val[l[0]] ^ l[1]


def _model_label(c, node, rp, spec, inp):
    """Translate a replacement label of the built gate `node` (a, b = its input wires in stored order, values on
    wires) into the label of FDHMaskModel (a, b = the model's arguments, values of the logical quantities)."""
    if rp in ("0", "1"):
        return rp
    nd = c.nodes[node]
    wire = nd[2] if rp in ("a", "na") else nd[3]
    neg = rp in ("na", "nb")
    if spec[0] == "therm":
        zw = {l[0] for l in inp["z"]}
        if spec[1] == 1 and wire in zw:              # server 1's thermometer inputs are the literals NOT z_p
            neg = not neg
        return ("a" if rp in ("a", "na") else "b") if not neg else ("na" if rp in ("a", "na") else "nb")
    xl, yl = spec[4], spec[5]                        # literals of the model's arguments a, b
    if wire == xl[0]:
        return "na" if neg ^ bool(xl[1]) else "a"
    assert wire == yl[0]
    return "nb" if neg ^ bool(yl[1]) else "b"


def fdh_padding_model_test(m, faults_per_kind=60, execs=24, seed=11):
    """Check FDHMaskModel.changed_blocks against the built circuit build_fdh_reconstruct(m, 1) on random faults of
    every kind and random executions (both servers' faults: a server-2 fault is modelled with base p_2)."""
    D, Dp, r1, r2 = fdh_params(m)
    model = FDHMaskModel(m)
    c, inp, out, masks, meta = build_fdh_reconstruct(m, 1, annotate=True)
    full = (1 << m) - 1
    h = seed
    def rnd():
        nonlocal h
        h = (h * 6364136223846793005 + 1442695040888963407) & ((1 << 64) - 1)
        return h >> 11
    subsets = colex_subsets(m, Dp)
    bykind = {}
    for node, spec in meta.items():
        bykind.setdefault(spec[0], []).append((node, spec))
    checked = nonempty = 0
    for kind, lst in sorted(bykind.items()):
        for _ in range(faults_per_kind):
            node, spec = lst[rnd() % len(lst)]
            rp = REPLS[rnd() % 6]
            for _ in range(execs):
                Sp = subsets[rnd() % len(subsets)]
                vb = sum(1 << p for p in Sp)
                S = full ^ vb
                z = rnd() & full
                q2 = z ^ vb
                vals = {}
                for p in range(m):
                    vals[inp["vp"][p][0]] = (vb >> p) & 1
                    vals[inp["z"][p][0]] = (z >> p) & 1
                    vals[inp["q2"][p][0]] = (q2 >> p) & 1
                g0 = _eval_lc(c, vals)
                g1 = _eval_lc(c, vals, (node, rp))
                mrp = _model_label(c, node, rp, spec, inp)
                got = sorted((j + 1, sum(1 << p for p in E)) for j in (0, 1) for E, lit in masks[j].items()
                             if g0(lit) != g1(lit))
                u1 = full ^ z                                    # p_1 = not z
                if kind == "therm":
                    j, tnode = spec[1], spec[2]
                    base = u1 if j == 1 else q2
                    want = model.changed_blocks(("therm", tnode, None, mrp), base, S)
                    want = sorted((j, E) for _, E in want)
                elif kind in ("and", "or", "mask"):
                    j, E, k = spec[1], spec[2], spec[3]
                    base = u1 if j == 1 else q2
                    want = sorted((j, E2) for _, E2 in model.changed_blocks((kind, E, k, mrp), base, S))
                else:
                    want = sorted(model.changed_blocks(("pi", spec[2], None, mrp), u1, S))
                assert got == want, ("pad model", m, spec, rp, S, z, got, want)
                checked += 1
                nonempty += 1 if got else 0
    assert nonempty > checked // 10, ("pad model test too weak", m, nonempty, checked)
    return checked


class _SplitMix:
    """splitmix64: a fixed, version-independent pseudo-random stream (only used to name witness candidates)."""

    def __init__(self, seed):
        self.s = seed & 0xFFFFFFFFFFFFFFFF

    def next(self):
        self.s = (self.s + 0x9E3779B97F4A7C15) & 0xFFFFFFFFFFFFFFFF
        z = self.s
        z = ((z ^ (z >> 30)) * 0xBF58476D1CE4E5B9) & 0xFFFFFFFFFFFFFFFF
        z = ((z ^ (z >> 27)) * 0x94D049BB133111EB) & 0xFFFFFFFFFFFFFFFF
        return z ^ (z >> 31)

    def below(self, n):
        return self.next() % n

    def sample(self, pool, k):
        pool = list(pool)
        for i in range(k):
            j = i + self.below(len(pool) - i)
            pool[i], pool[j] = pool[j], pool[i]
        return pool[:k]


def pad_candidate(M, idx, cls, trial):
    """The trial-th candidate execution (u = p_1, S) for fault class number idx (deterministic)."""
    m, tau, full = M.m, M.tau, M.full
    g = _SplitMix(((m * 1000003 + idx) * 1000003 + trial) * 0x2545F4914F6CDD1D)
    kind, E0, k0, rp = cls
    base = 0
    if kind in ("and", "or") or (kind in ("mask", "pi") and g.below(2)):
        base = E0
    l0 = base.bit_length() - 1 if base else -1
    need = tau - _pcnt(base)
    below = [p for p in range(max(l0, 0)) if not (base >> p) & 1]
    above = list(range(l0 + 1, m))
    hmin, hmax = max(0, need - len(below)), min(len(above), need)
    h = hmin + g.below(hmax - hmin + 1) if g.below(2) else min(hmax, hmin + g.below(3))
    S = base
    for p in g.sample(above, h):
        S |= 1 << p
    for p in g.sample(below, need - h):
        S |= 1 << p
    mode = g.below(5)
    if mode == 0:
        u = g.next() & full
    elif mode in (1, 2):
        kt = k0 if kind in ("and", "or") else tau
        wt = min(m, max(0, kt + g.below(9) - 4))
        u = 0
        for p in g.sample(range(m), wt):
            u |= 1 << p
        if mode == 2 and kind in ("and", "or"):
            u ^= E0 & ~(1 << (E0.bit_length() - 1))           # target |u xor 1_P| instead of |u|
    elif mode == 3:
        a = g.below(m + 1)
        b = a + g.below(m + 1 - a)
        u = ((1 << b) - 1) ^ ((1 << a) - 1)
        if g.below(2):
            u ^= full
        for _ in range(g.below(3)):
            u ^= 1 << g.below(m)
    else:
        u = (g.next() & S) | ((full & ~S) if g.below(2) else 0)
    return u, S


def pad_T(M, blocks, u, S, j, seed):
    """The j-th candidate coefficient set T (a D-subset of a changed block's stored point)."""
    g = _SplitMix(seed * 0x9E3779B97F4A7C15 + j)
    jb, E = blocks[g.below(len(blocks))]
    y = M.stored_point(jb, E, u, S)
    T = 0
    for p in g.sample([p for p in range(M.m) if (y >> p) & 1], M.tau):
        T |= 1 << p
    return T


def pad_check(M, idx, cls, trial, j):
    u, S = pad_candidate(M, idx, cls, trial)
    bl = M.changed_blocks(cls, u, S)
    if not bl:
        return False
    T = pad_T(M, bl, u, S, j, (idx << 20) + trial)
    return M.parity(bl, u, S, T) == 1


def pad_encode(pairs):
    import zlib, base64
    out = bytearray()
    for a in (x for pr in pairs for x in pr):
        while True:
            b = a & 0x7F
            a >>= 7
            out.append(b | (0x80 if a else 0))
            if not a:
                break
    return base64.b64encode(zlib.compress(bytes(out), 9)).decode()


def pad_decode(s):
    import zlib, base64
    raw = zlib.decompress(base64.b64decode(s))
    vals, a, sh = [], 0, 0
    for b in raw:
        a |= (b & 0x7F) << sh
        sh += 7
        if not b & 0x80:
            vals.append(a)
            a, sh = 0, 0
    return list(zip(vals[0::2], vals[1::2]))


def fdh_padding_certificate(m, data):
    """Verify one witness per fault class of the mask logic at instance m (see the Part E header)."""
    M = FDHMaskModel(m)
    cls = M.classes()
    pairs = pad_decode(data)
    assert len(pairs) == len(cls), ("witness count", m, len(pairs), len(cls))
    for idx, (c, (trial, j)) in enumerate(zip(cls, pairs)):
        assert pad_check(M, idx, c, trial, j), ("no witness", m, idx, c)
    return len(cls)

# =====================================================================================================================
# Part D. Native points, nominated direct sums and the Yukon entrypoint (proof.md section 6).
# =====================================================================================================================
FDH_MS = [21, 29]
QPARAMS = [(m, (m - 1) // 2) for m in FDH_MS]       # query instances (m, D') built by Part A


def split_best_b(n0):
    best = None
    for b in range(1, n0.bit_length()):
        if (1 << b) < n0:
            g = split_GR(n0, b)
            if best is None or g < best[0]:
                best = (g, b)
    return best[1]


def split_point(n0, b=None, w=W):
    if b is None:
        b = split_best_b(n0)
    servers = []
    for hh in ((n0 + 1) // 2, n0 // 2):
        R = -(-hh // w)
        servers.append(dict(S=hh, R=R, B=R, U=hh, GA=0, GP=0, Cq=0, Ca=hh))
    return dict(family="split-download", variant="split-download-SA", params=dict(n0=n0, b=b),
                n0=n0, servers=servers, GQ=0, GR=split_GR(n0, b), kc="perfect", kp="perfect")


N13 = 10 ** 13
# Nominated direct sums at n = 10^13: (FDH instance m, copies a); the second part is one copy of the split-download
# point with n0 = n - a * n0(FDH m), so that a * n0_X + n0_Y = n exactly.  (The headline, copies of fdh29, is a
# copies conversion of a native point and needs no nomination.)
NOMS13 = [(21, 524), (21, 209), (21, 174)]


def _fdh_n0(m):
    return W * comb(m, (m + 1) // 2)


def point_id(p):
    if p["family"] == "fd-half":
        return "fdh%d" % p["params"]["m"]
    return "split_%d" % p["n0"]


def native_points():
    pts = [fdh_point(m) for m in FDH_MS]
    for m, a in NOMS13:
        pts.append(split_point(N13 - a * _fdh_n0(m)))
    return pts


def nominations():
    return [{"n": str(N13), "X": "fdh%d" % m, "a": str(a), "Y": "split_%d" % (N13 - a * _fdh_n0(m)), "b": "1"}
            for m, a in NOMS13]


def small_case_test():
    checked = query_small_case_test()
    for m, Dp in QPARAMS:
        checked += query_exhaustive_check(m, Dp)
    checked += fdh_padding_model_test(9)
    checked += fdh_padding_model_test(13, faults_per_kind=30, execs=16)
    checked += split_small_case_test()
    checked += fdh_small_case_test()
    return checked


def _pt_json(p):
    s1, s2 = p["servers"]
    f = ("S", "R", "B", "U", "GA", "GP", "Cq", "Ca")
    return {"id": point_id(p), "n0": str(p["n0"]), "s1": [str(s1[k]) for k in f], "s2": [str(s2[k]) for k in f],
            "gq": str(p["GQ"]), "gr": str(p["GR"]), "kc": "p", "kp": "p"}


def _read_witness(m):
    """The witness file pad_witness_<m>.txt (next to this script, or under files/ in the verifier sandbox)."""
    import os
    here = os.path.dirname(os.path.abspath(__file__))
    for d in (here, os.path.join(here, "files"), os.path.join(here, "submission")):
        f = os.path.join(d, "pad_witness_%d.txt" % m)
        if os.path.exists(f):
            with open(f) as fh:
                return fh.read().strip()
    raise FileNotFoundError("pad_witness_%d.txt" % m)


def _yukon_entrypoint():
    import json as _json, sys as _sys
    raw = _sys.stdin.read().strip()
    req = _json.loads(raw) if raw else {"mode": "size", "k": 13}
    mode = req.get("mode")
    if mode == "small_case_test":
        part = req.get("part", "all")
        checked = small_case_test()
        print(_json.dumps({"mode": "small_case_test", "passed": True, "checked": checked}))
    elif mode == "irredundancy":
        pad = {}
        for m in FDH_MS:
            pad[str(m)] = fdh_padding_certificate(m, _read_witness(m))
        res = {}
        for m, Dp in QPARAMS:
            res["%d, %d" % (m, Dp)] = query_irredundancy_certificate(m, Dp)
        ok = all(r["left2"] == 0 and r["not_gates"] == 0 for r in res.values())
        print(_json.dumps({"mode": "irredundancy", "passed": ok, "padding_certificate": {"passed": True,
                           "classes_checked": pad}, "query_irredundancy": {"passed": ok, "instances": res}}))
    elif mode == "size":
        k = int(req["k"])
        pts = [_pt_json(p) for p in native_points()]
        noms = nominations() if k == 13 else []
        print(_json.dumps({"mode": "size", "k": k, "count": len(pts), "pts": pts, "noms": noms}))
    else:
        raise ValueError("unknown mode: %r" % (mode,))


if __name__ == "__main__":
    _yukon_entrypoint()
