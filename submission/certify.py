"""Irredundancy certification for this submission (proof.md II.5 and Appendix A), outside the 120 s sandbox.

Usage (from the repository root):
    python3 submission/certify.py query M        # M in {21, 29}: query circuit build_query(M, (M-1)/2)
    python3 submission/certify.py masks M        # M in {7, 9, 11}: FDH predicate/thermometer/tree/mask circuit

Both run the protected scanner checkers/odc_scan.py (scan_circuit_odc).  A gate reported non-replaceable on a
subset of valid inputs is non-replaceable on the whole domain, so zero findings on the subset certify the circuit.
"""
import importlib.util, os, random, sys, time
from math import comb
sys.dont_write_bytecode = True
HERE = os.path.dirname(os.path.abspath(__file__))


def _load(name, path):
    s = importlib.util.spec_from_file_location(name, path)
    mod = importlib.util.module_from_spec(s)
    s.loader.exec_module(mod)
    return mod


c = _load("costs", os.path.join(HERE, "costs.py"))
odc = _load("odc_scan", os.path.join(HERE, "..", "checkers", "odc_scan.py"))

# witness ranks found by a bit-sliced search over all ranks for the gates that the structured sample alone left
WITNESS = {21: [], 29: [73968830]}


def query_ranks(m, D, N=60000):
    """First and last 4096 ranks, the colex boundary ranks C(p, t) - 2 .. C(p, t) + 1 behind every prefix,
    seeded random ranks up to N, and the witness ranks."""
    cap = comb(m, D)
    rng = random.Random(12345 + m)
    vals = set(range(min(4096, cap))) | set(range(max(0, cap - 4096), cap))
    for p in range(m - 1, -1, -1):
        for t in range(1, D + 1):
            if t <= p + 1 and D - t <= m - 1 - p:
                pref = sum(comb(p + 1 + i, t + i + 1) for i in range(D - t))
                cv = comb(p, t)
                for sv in (cv - 2, cv - 1, cv, cv + 1):
                    if 0 <= sv < comb(p + 1, t):
                        vals.add(pref + sv)
    if cap <= 400000:                          # small instance: every rank
        return list(range(cap))
    while len(vals) < N:
        vals.add(rng.randrange(cap))
    vals |= set(WITNESS.get(m, []))
    return sorted(vals)


def certify_query(m):
    D = (m - 1) // 2
    vals = query_ranks(m, D)
    circ, s, z, v, q2 = c.build_query(m, D)
    t = time.time()
    rep = odc.scan_circuit_odc(circ, v + q2, s, vals, coin_wires=z, full=False)
    print("query", m, D, "ranks", len(vals), "gates", rep["total_counted_gates"], "const", rep["const_replaceable_count"],
          "wire", rep["input_wire_replaceable_count"], "absorbable_not", rep["not_absorbable_count"],
          "%.1fs" % (time.time() - t), flush=True)
    return rep["const_replaceable_count"] + rep["input_wire_replaceable_count"] + rep["not_absorbable_count"]


class _C:
    pass


def certify_masks(m):
    D, Dp, r1, r2 = c.fdh_params(m)
    rc, inp, out, masks = c.build_fdh_reconstruct(m, 1)
    outs = sorted({l[0] for j in (0, 1) for l in masks[j].values() if l[0] >= 0})
    wires = [l[0] for l in inp["vp"] + inp["z"] + inp["q2"]]
    vals = []
    for Sp in c.colex_subsets(m, Dp):          # every valid (v', z): q2 = z XOR v'
        vb = sum(1 << p for p in Sp)
        for z in range(1 << m):
            vals.append(vb | (z << m) | ((z ^ vb) << (2 * m)))
    cc = _C()
    cc.nodes = rc.nodes
    bad = 0
    for full in (False, True):
        t = time.time()
        rep = odc.scan_circuit_odc(cc, outs, wires, vals, full=full)
        print("masks", m, "full" if full else "std", "gates", rep["total_counted_gates"], "const",
              rep["const_replaceable_count"], "wire", rep["input_wire_replaceable_count"], "absorbable_not",
              rep["not_absorbable_count"], "%.1fs" % (time.time() - t), flush=True)
        bad += rep["const_replaceable_count"] + rep["input_wire_replaceable_count"] + rep["not_absorbable_count"]
    return bad


if __name__ == "__main__":
    what, m = sys.argv[1], int(sys.argv[2])
    bad = certify_query(m) if what == "query" else certify_masks(m)
    print("CERTIFIED" if bad == 0 else "FINDINGS", flush=True)
    sys.exit(1 if bad else 0)
