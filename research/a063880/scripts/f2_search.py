"""Track B: exact search for |F|=2 solutions at infinity, target T (default 100/91), primes >= pmin (5),
with fixed exponents (e,f) and Euler set S:

    r(p,e) r(q,f) prod_{s in S} s/(s-1) = T,   p,q,s distinct primes >= pmin, S nonempty.

By Lemma B2 (2-adic):  sum_{s in S} v2(s-1) = a(e)+a(f) - v2(T) =: K  (exactly), so 1 <= |S| <= K.

Search: increasing primes, each labelled E / F / S, exact Fractions.
  * break rule: remaining m factors are each < x/(x-1) for base >= x (r(x,e) < x/(x-1)); if
    (x/(x-1))^m <= residual, nothing with smallest base >= x works (monotone in x).
  * m = 1: closed form.  S: residual = s/(s-1) iff A-B = 1, s = A.  E/F: r(.,e) strictly decreasing,
    exact integer bisection for p with r(p,e) = residual.
  * m >= 2 windows wider than CAP are NOT enumerated: recorded as INCONCLUSIVE nodes.
Output: COMPLETE (no inconclusive nodes) or INCONCLUSIVE with the list of open nodes.

Usage: python -I f2_search.py e f [CAP] [Tnum Tden pmin]
"""
import sys, os, time
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from fractions import Fraction as Fr
from a063880lib import is_prime_certain, primes_upto, vp

def sig(x, e): return (x ** (e + 1) - 1) // (x - 1)
def rr(x, e): return Fr(sig(x, e), 1 + x ** e)
def a2(e): return -1 if e % 2 == 0 else vp(e + 1, 2) - 1

PR = primes_upto(10 ** 7)

def solve_exact_last(res, e, lo):
    """prime p >= lo with r(p,e) == res (exact); r decreasing in p."""
    if res <= 1:
        return []
    if rr(lo, e) < res:
        return []
    # find largest x with r(x,e) >= res : upper bound via r(x,e) < x/(x-1) -> x < res/(res-1)
    hi = int(res / (res - 1)) + 2
    a, b = lo, hi
    while b - a > 1:
        mid = (a + b) // 2
        if rr(mid, e) >= res:
            a = mid
        else:
            b = mid
    out = []
    for x in (a, a + 1):
        if x >= lo and rr(x, e) == res and is_prime_certain(x):
            out.append(x)
    return out

def run(e, f, CAP, T=Fr(100, 91), pmin=5):
    K = a2(e) + a2(f) - vp(T.numerator, 2) + vp(T.denominator, 2)
    st = {"nodes": 0, "sols": [], "inconclusive": [], "K": K}
    if K < 1:
        return st
    def go(res, i, need, Ssum, chosen):
        # need: dict label->count remaining
        st["nodes"] += 1
        m = need['E'] + need['F'] + need['S']
        if m == 0:
            if res == 1 and Ssum == K:
                st["sols"].append(chosen)
            return
        if res <= 1:
            return
        lo = PR[i] if i < len(PR) else None
        if m == 1:
            lab = [k for k in need if need[k]][0]
            if lab == 'S':
                A, B = res.numerator, res.denominator
                if A - B == 1 and A >= lo and is_prime_certain(A) and Ssum + vp(A - 1, 2) == K:
                    st["sols"].append(chosen + [('S', A)])
            else:
                ex = e if lab == 'E' else f
                for p in solve_exact_last(res, ex, lo):
                    if Ssum == K:
                        st["sols"].append(chosen + [(lab, p, ex)])
            return
        # window width estimate (exact integer bound on smallest base): (x/(x-1))^m > res
        A, B = res.numerator, res.denominator
        # smallest x with (x/(x-1))^m <= res  -> binary search
        a_, b_ = 2, 4
        while b_ ** m * B > A * (b_ - 1) ** m:
            b_ *= 2
        while b_ - a_ > 1:
            mid = (a_ + b_) // 2
            if mid ** m * B > A * (mid - 1) ** m:
                a_ = mid
            else:
                b_ = mid
        xmax = a_
        if xmax - lo > CAP:
            st["inconclusive"].append((str(res), lo, xmax, dict(need), Ssum, chosen))
            return
        if xmax > PR[-1]:
            st["inconclusive"].append(("sieve", lo, xmax, dict(need), Ssum, chosen))
            return
        j = i
        while j < len(PR) and PR[j] <= xmax:
            x = PR[j]
            for lab in ('E', 'F', 'S'):
                if not need[lab]:
                    continue
                if lab == 'S':
                    v = Fr(x, x - 1)
                    ns = Ssum + vp(x - 1, 2)
                    if ns > K or ns + (need['S'] - 1) > K:
                        continue
                else:
                    v = rr(x, e if lab == 'E' else f)
                    ns = Ssum
                if v >= res:
                    continue
                if lab == 'E' and e == f and need['F'] and False:
                    pass
                nd = dict(need); nd[lab] -= 1
                go(res / v, j + 1, nd, ns, chosen + [(lab, x)])
            j += 1
    t0 = time.time()
    start = next(i for i, p in enumerate(PR) if p >= pmin)
    for nS in range(1, K + 1):
        go(T, start, {'E': 1, 'F': 1, 'S': nS}, 0, [])
    st["time"] = time.time() - t0
    return st

if __name__ == "__main__":
    e, f = int(sys.argv[1]), int(sys.argv[2])
    CAP = int(sys.argv[3]) if len(sys.argv) > 3 else 10 ** 6
    T = Fr(int(sys.argv[4]), int(sys.argv[5])) if len(sys.argv) > 5 else Fr(100, 91)
    pmin = int(sys.argv[6]) if len(sys.argv) > 6 else 5
    st = run(e, f, CAP, T, pmin)
    verdict = "COMPLETE" if not st["inconclusive"] else "INCONCLUSIVE(%d open nodes)" % len(st["inconclusive"])
    print("T=%s e=%d f=%d K=%d nodes=%d sols=%s time=%.1fs %s" % (T, e, f, st["K"], st["nodes"], st["sols"], st.get("time", 0), verdict))
    for x in st["inconclusive"][:5]:
        print("  open:", x)
