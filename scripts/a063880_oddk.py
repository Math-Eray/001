"""All odd cores with exactly k primes (all exponents >= 2), rigorously.

Primes are chosen in increasing order p_1 < ... < p_k.  With L(p) = p/(p-1):

* Size: the remaining m primes (all >= p_j) contribute < L(p_j)^m, so
  prod_{i<j} r_i * L(p_j)^m > 2 is necessary.  If prod_{i<j} L(p_i) < 2 this
  bounds p_j directly.
* Gap (the non-degeneracy check): otherwise the first j-1 ratios must satisfy
  2 / L(p_j)^m < prod_{i<j} r_i < 2  (strictly below 2, since the remaining
  ratios exceed 1; equality 2 would be a core with fewer primes).  We search
  for the least threshold P such that `can(2/L(P)^m, 2, first)` finds no
  product in (2/L(P)^m, 2) -- an exact certificate that the products of the
  first j-1 ratios stay away from 2 -- and then p_j < P.  If the products
  accumulated at 2 (a limit equation), no threshold would exist and the search
  would not terminate.

For each complete prime tuple the exponents are decided by
a063880_verify.solve (exact, no exponent cap).
"""
import os
import sys
from fractions import Fraction as F

sys.path.insert(0, os.path.dirname(__file__))
import a063880_verify as V  # noqa: E402

isprime = lambda n: n > 1 and all(n % d for d in range(2, int(n ** 0.5) + 1))
L = lambda p: F(p, p - 1)


def next_primes(p):
    q = p + 1
    while True:
        if q % 2 and isprime(q):
            yield q
        q += 1


def _clear(first, m, P):
    """True iff no product of ratios of `first` lies in (2/L(P)^m, 2]."""
    V.steps = 0
    w = V.can(2 / L(P) ** m, F(2), first)
    if w is None:
        return True
    prod = 1
    for q, e in zip(first, w):
        prod *= V.r(q, e)
    if prod == 2:
        raise RuntimeError(f"core with fewer primes: {first} {w}")
    return False


def gap_threshold(first, m):
    """A bound P with p_j < P, certified by `can`; raises if 2 is approached.

    `_clear` is monotone in P (larger P gives a smaller interval), so after
    doubling we bisect down to the least certified P."""
    P = first[-1] + 2
    while not _clear(first, m, P):
        P = 2 * P
    lo, hi = P // 2, P  # _clear(hi) holds; _clear(lo) fails or lo is too small
    while hi - lo > 1:
        mid = (lo + hi) // 2
        if mid > first[-1] and _clear(first, m, mid):
            hi = mid
        else:
            lo = mid
    return hi


def cores(k, p1_filter=None, p2_filter=None):
    found, tuples = [], []

    def rec(first):
        j = len(first)
        if j == k:
            tuples.append(tuple(first))
            V.steps = 0
            for e in V.solve(F(2), list(first), []):
                found.append((tuple(first), e))
            return
        m = k - j  # primes still to choose, including p_{j+1}
        start = first[-1] if first else 1
        Lfirst = 1
        for q in first:
            Lfirst *= L(q)
        bound = gap_threshold(first, m) if (first and Lfirst >= 2) else None
        for p in next_primes(start):
            if p < 3:
                continue
            if j == 0 and p1_filter is not None and not p1_filter(p):
                if Lfirst * L(p) ** m <= 2:
                    break
                continue
            if j == 1 and p2_filter is not None and not p2_filter(p):
                if Lfirst * L(p) ** m <= 2:
                    break
                continue
            if Lfirst * L(p) ** m <= 2:
                break
            if bound is not None and p >= bound:
                break
            rec(first + [p])

    rec([])
    return found, tuples


if __name__ == "__main__":
    k = int(sys.argv[1])
    # optional filters to split the search across processes, e.g. "p1=3" "p2!=5"
    filt = {}
    for arg in sys.argv[2:]:
        key, neg = arg[:2], "!=" in arg
        v = int(arg.split("=")[-1])
        filt[key] = (lambda v, neg: (lambda p: (p != v) if neg else (p == v)))(v, neg)
    found, tuples = cores(k, filt.get("p1"), filt.get("p2"))
    print(f"k={k}: {len(tuples)} prime tuples checked; odd cores found: {found}")
    print("  first tuples:", tuples[:8], "..." if len(tuples) > 8 else "")
