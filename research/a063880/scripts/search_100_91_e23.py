"""Track A3: exhaustive exact search for  prod_{p in P} r(p,2) * prod_{q in Q} r(q,3) = T
with |P| = nP, |Q| = nQ, all primes >= pmin, distinct.  Default T = 100/91, pmin = 5.

Usage: python -I search_100_91_e23.py nP nQ [Tnum Tden pmin]

Pruning (each proved in VERIFIED_LEMMAS/A3_pruning.md):
  (P1) choose primes in increasing order; at a node with residual T'=A/B, m = remaining count,
       next prime p:  the remaining product is < prod_{i<m} r(p_i,3) where p_1<...<p_m are the m
       smallest primes >= p (r(x,2) < r(x,3), both strictly decreasing in x).  If that bound < T'
       no completion with smallest prime >= p exists -> break (monotone in p).
       If bound == T' only the all-exponent-3 consecutive configuration can match; we do not
       prune on equality.
  (P2) m > 1: a chosen factor must be < T' strictly (remaining factors are > 1).
  (P3) m == 1: Lemma A2 gives p = A - B directly.
Leaves are re-verified from scratch by recomputing the full product.
"""
import sys, time
sys.path.insert(0, __import__('os').path.dirname(__file__))
from a063880lib import r, div, mul, red, is_prime_certain, last_prime_reconstruct, primes_upto

LIM = 2 * 10 ** 7
PR = primes_upto(LIM)

def nth_primes_from(idx, m):
    """m consecutive primes starting at index idx (extend with MR beyond sieve)."""
    out = PR[idx: idx + m]
    x = out[-1] + 2 if out else PR[-1] + 2
    while len(out) < m:
        if is_prime_certain(x):
            out.append(x)
        x += 2
    return out

def run(nP, nQ, T=(100, 91), pmin=5):
    stats = {"nodes": 0, "leaf_checks": 0, "maxp_loop": 0, "sols": []}

    def bound_ok(res, idx, m):
        # (P1): is prod_{i<m} r(p_i,3) >= res ?
        ps = nth_primes_from(idx, m)
        num = den = 1
        for p in ps:
            a, b = r(p, 3)
            num *= a
            den *= b
        return num * res[1] >= den * res[0]

    def go(res, idx, c2, c3, chosen):
        stats["nodes"] += 1
        m = c2 + c3
        if m == 1:
            stats["leaf_checks"] += 1
            used = {p for p, _ in chosen}
            lower = chosen[-1][0] if chosen else pmin - 1
            exps = (2,) if c2 else (3,)
            for (p, e) in last_prime_reconstruct(res, used, lower, exps):
                sol = chosen + [(p, e)]
                # independent verification
                v = (1, 1)
                for (pp, ee) in sol:
                    v = mul(v, r(pp, ee))
                assert v == red(*T)
                stats["sols"].append(sol)
            return
        i = idx
        while True:
            if i >= len(PR):
                raise RuntimeError("sieve limit reached; enlarge LIM (search INCONCLUSIVE)")
            p = PR[i]
            if not bound_ok(res, i, m):
                break
            stats["maxp_loop"] = max(stats["maxp_loop"], p)
            for e, cnt in ((2, c2), (3, c3)):
                if cnt == 0:
                    continue
                v = r(p, e)
                if v[0] * res[1] >= v[1] * res[0]:   # v >= res : (P2)
                    continue
                go(div(res, v), i + 1, c2 - (e == 2), c3 - (e == 3), chosen + [(p, e)])
            i += 1

    start = next(i for i, p in enumerate(PR) if p >= pmin)
    t0 = time.time()
    go(red(*T), start, nP, nQ, [])
    return stats, time.time() - t0

if __name__ == "__main__":
    a = list(map(int, sys.argv[1:]))
    nP, nQ = a[0], a[1]
    T = (a[2], a[3]) if len(a) >= 4 else (100, 91)
    pmin = a[4] if len(a) >= 5 else 5
    st, dt = run(nP, nQ, T, pmin)
    print("T=%d/%d pmin=%d |P|=%d |Q|=%d  nodes=%d leaves=%d max_loop_prime=%d sols=%s  %.1fs COMPLETE"
          % (T[0], T[1], pmin, nP, nQ, st["nodes"], st["leaf_checks"], st["maxp_loop"], st["sols"], dt))
