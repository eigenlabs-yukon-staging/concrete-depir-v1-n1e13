"""Cost script: split full download with a storage-access (Klein-Paterson type) client circuit (rules.md rev 6.4).

Standard library only, exact integers, deterministic.  It evaluates exactly the expressions of the cost theorem in
proof.md (section 0 / section 5) and lists the native point of the submission.  Every count is a closed form (no
count is procedure-defined); G_R's closed form is proved in proof.md section 4.4.  As an additional check,
small_case_test() builds the reconstruction circuit of proof.md section 4.4 (build_reconstruct) at small parameters,
checks that its size equals the closed form, and evaluates it on every valid input (every index below n0 and every
database) against a direct computation of x_i.

Parameters: n0 >= 3 (database bits) and b >= 1 (low index bits used inside a group) with 2^b < n0.
    w = 32768, h1 = ceil(n0 / 2), h2 = floor(n0 / 2)
    server j stores x restricted to its half: S_j = h_j, R_j = B_j = ceil(h_j / w), U_j = h_j,
                                              G_A,j = 0, G_P,j = 0, C_q,j = 0, C_a,j = h_j
    client: G_Q = 0,
            G_R = dec(b) + (K - 1) (2^(b+1) - 1) + [r >= 2] (2 r - 1) + 3 (K - 1)
            with K = ceil(n0 / 2^b), r = n0 - (K - 1) 2^b, dec(1) = 0, dec(b) = 2^b + dec(ceil(b/2)) + dec(floor(b/2)).
    errors: perfect correctness, perfect privacy.
"""
import itertools
import json
import sys
from functools import lru_cache

W = 32768
ZERO, ONE = -1, -2


# ----------------------------------------------------------------------------- circuit builder
class Circuit:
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


def lit_and(c, la, lb):
    """AND of two literals (wire, neg): one gate whose table absorbs both polarities."""
    (a, na), (b, nb) = la, lb
    table = 0
    for x in (0, 1):
        for y in (0, 1):
            if (x ^ na) & (y ^ nb):
                table |= 1 << (2 * x + y)
    return (c.gate(table, a, b), 0)


def AND(c, a, b):
    return c.gate(0b1000, a, b)


def OR(c, a, b):
    return c.gate(0b1110, a, b)


def XOR(c, a, b):
    return c.gate(0b0110, a, b)


def MUX(c, s, a, b):
    """s ? b : a  =  a XOR (s AND (a XOR b)): 3 gates."""
    return XOR(c, a, AND(c, s, XOR(c, a, b)))


# ----------------------------------------------------------------------------- closed forms
@lru_cache(maxsize=None)
def dec(b):
    """Gates of decoder(b): one-hot of b index bits (b = 1: two literals, no gate)."""
    if b <= 1:
        return 0
    return (1 << b) + dec((b + 1) // 2) + dec(b // 2)


def geometry(n0, b):
    if not (n0 >= 3 and b >= 1 and (1 << b) < n0):
        raise ValueError("needs n0 >= 3, b >= 1, 2^b < n0")
    G = 1 << b
    K = -(-n0 // G)
    r = n0 - (K - 1) * G
    return G, K, r


def GR_closed(n0, b):
    G, K, r = geometry(n0, b)
    return dec(b) + (K - 1) * (2 * G - 1) + (2 * r - 1 if r >= 2 else 0) + 3 * (K - 1)


def index_width(n0):
    return max(1, (n0 - 1).bit_length())


# ----------------------------------------------------------------------------- the reconstruction circuit
def decoder(c, bits):
    """One-hot literals e_k = [bits == k], k in [0, 2^len(bits)), bits LSB first.
    len 1: literals (bit, neg=1) and (bit, neg=0).  len >= 2: split into the low ceil(len/2) bits and the
    high floor(len/2) bits, decode both recursively, and AND every pair (one gate each, polarities absorbed)."""
    if len(bits) == 1:
        return [(bits[0], 1), (bits[0], 0)]
    h = (len(bits) + 1) // 2
    lo = decoder(c, bits[:h])
    hi = decoder(c, bits[h:])
    return [lit_and(c, lo[k & ((1 << h) - 1)], hi[k >> h]) for k in range(1 << len(bits))]


def mux_tree(c, items, sel):
    """Tree of 2-way multiplexers over `items` (wires) by the binary index `sel` (LSB first), pairing (2a, 2a+1)
    at each level and passing an odd last item up unchanged (same shape as reference build_mux_tree)."""
    level = 0
    while len(items) > 1:
        nxt = [MUX(c, sel[level], items[a], items[a + 1]) for a in range(0, len(items) - 1, 2)]
        if len(items) % 2:
            nxt.append(items[-1])
        items, level = nxt, level + 1
    return items[0]


def build_reconstruct(n0, b):
    """Client reconstruction circuit.  Inputs: index i (index_width(n0) wires, LSB first), answer a1 (h1 wires) and
    answer a2 (h2 wires); x = a1 || a2.  Output: x_i.  Returns (circuit, idx_wires, data_wires, output)."""
    G, K, r = geometry(n0, b)
    c = Circuit()
    ell = index_width(n0)
    idx = [c.input() for _ in range(ell)]
    data = [c.input() for _ in range(n0)]          # a1 followed by a2: data[t] = x_t
    e = decoder(c, idx[:b])                        # e_k = [i mod 2^b == k]
    y = []
    for g in range(K):
        size_g = G if g < K - 1 else r
        if size_g == 1:                            # last group of one bit: selected only when i mod 2^b == 0
            y.append(data[g * G])
            continue
        terms = [lit_and(c, e[k], (data[g * G + k], 0))[0] for k in range(size_g)]
        acc = terms[0]
        for t in terms[1:]:
            acc = OR(c, acc, t)
        y.append(acc)
    out = mux_tree(c, y, idx[b:])                  # select y_{floor(i / 2^b)}
    return c, idx, data, out


# ----------------------------------------------------------------------------- the cost theorem
def point(n0, b, w=W):
    h1, h2 = (n0 + 1) // 2, n0 // 2
    servers = []
    for h in (h1, h2):
        R = -(-h // w)
        servers.append(dict(S=h, R=R, B=R, U=h, GA=0, GP=0, Cq=0, Ca=h))
    return dict(family="split-download", variant="split-download-SA", params=dict(n0=n0, b=b),
                n0=n0, servers=servers, GQ=0, GR=GR_closed(n0, b), kc="perfect", kp="perfect")


# Native point: n0 = 10^13 (served at n = 10^13 by the padding conversion with nothing to pad), b = 22 (the b
# minimising G_R at this n0).
PARAMS = [(10 ** 13, 22)]


def native_points():
    return [point(n0, b) for n0, b in PARAMS]


# ----------------------------------------------------------------------------- small-case test (rules section 8.5)
def _eval_sliced(c, values, out, mask):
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


def _eval_sliced_node(nd, val, mask):
    t, a, b = nd[1], val[nd[2]], val[nd[3]]
    r = 0
    if t & 1: r |= ~a & ~b
    if t & 2: r |= ~a & b
    if t & 4: r |= a & ~b
    if t & 8: r |= a & b
    return r & mask


def check_exhaustive(n0, b):
    """Every index i < n0 and every database x in {0,1}^n0 (bit-sliced over all 2^n0 databases)."""
    c, idx, data, out = build_reconstruct(n0, b)
    assert c.size([out]) == GR_closed(n0, b), ("size", n0, b, c.size([out]), GR_closed(n0, b))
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
        assert _eval_sliced(c, values, out, mask) == cols[i], ("value", n0, b, i)
        checked += nx
    return checked


def check_random(n0, b, trials, seed):
    """Larger cases: the built circuit's size equals the closed form, and on every index i < n0 it outputs x_i for
    `trials` pseudo-random databases evaluated in parallel (plus the all-zero and all-one databases)."""
    c, idx, data, out = build_reconstruct(n0, b)
    assert c.size([out]) == GR_closed(n0, b), ("size", n0, b)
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
        assert _eval_sliced(c, values, out, mask) == cols[i], ("value", n0, b, i)
        checked += lanes
    return checked


EXHAUSTIVE_CASES = [(n0, b) for n0 in range(3, 15) for b in range(1, 5) if (1 << b) < n0]
RANDOM_CASES = [(n0, b) for n0 in (33, 64, 65, 97, 130, 257, 300, 513, 1000, 1025) for b in (1, 2, 3, 4, 5, 6)
                if (1 << b) < n0]


def small_case_test():
    checked = 0
    for n0, b in EXHAUSTIVE_CASES:
        checked += check_exhaustive(n0, b)
    for n0, b in RANDOM_CASES:
        checked += check_random(n0, b, 64, n0 * 1000 + b)
    # closed form of dec(b) against the built decoder for every b <= 16.  This covers every b of the tests and
    # every sub-decoder width reached by the recursion of the listed point's b = 22 (22 -> 11, 11 -> 6 + 5,
    # 6 -> 3 + 3, 5 -> 3 + 2, 3 -> 2 + 1, 2 -> 1 + 1); the top level of decoder(22) is the same code path
    # (2^22 AND gates on pairs of 11-bit one-hot outputs), not built here to stay within the 512 MB sandbox.
    for b in range(1, 17):
        c = Circuit()
        bits = [c.input() for _ in range(b)]
        e = decoder(c, bits)
        assert c.size([u for u, _ in e]) == dec(b), ("dec", b)
        if b <= 12:                                 # every input value v < 2^b, one lane per value
            lanes = 1 << b
            mask = (1 << lanes) - 1
            vals = {bits[p]: sum(1 << v for v in range(lanes) if (v >> p) & 1) for p in range(b)}
            full = dict(vals)
            for v_, nd in enumerate(c.nodes):
                if nd[0] == "g":
                    full[v_] = _eval_sliced_node(nd, full, mask)
            for k, (u, ng) in enumerate(e):
                got = full[u] ^ (mask if ng else 0)
                assert got == 1 << k, ("dec value", b, k)
    # listed points: same closed form, and per-server values as stated in proof.md
    for p in native_points():
        n0, b = p["params"]["n0"], p["params"]["b"]
        assert p["GR"] == GR_closed(n0, b)
        assert sum(s["S"] for s in p["servers"]) == n0
    return checked


# ----------------------------------------------------------------------------- Yukon entrypoint
def _pt_json(p, pid):
    s1, s2 = p["servers"]
    f = ("S", "R", "B", "U", "GA", "GP", "Cq", "Ca")
    return {"id": pid, "n0": str(p["n0"]), "s1": [str(s1[k]) for k in f], "s2": [str(s2[k]) for k in f],
            "gq": str(p["GQ"]), "gr": str(p["GR"]), "kc": "p", "kp": "p"}


def _yukon_entrypoint():
    raw = sys.stdin.read().strip()
    req = json.loads(raw) if raw else {"mode": "size", "k": 13}
    mode = req.get("mode")
    if mode == "small_case_test":
        checked = small_case_test()
        print(json.dumps({"mode": "small_case_test", "passed": True, "checked": checked,
                          "exhaustive_cases": len(EXHAUSTIVE_CASES), "random_cases": len(RANDOM_CASES)}))
    elif mode == "size":
        k = int(req["k"])
        pts = [_pt_json(p, "split%d_b%d" % (len(str(p["n0"])) - 1, p["params"]["b"])) for p in native_points()]
        print(json.dumps({"mode": "size", "k": k, "count": len(pts), "pts": pts, "noms": []}))
    else:
        raise ValueError("unknown mode: %r" % (mode,))


if __name__ == "__main__":
    _yukon_entrypoint()
