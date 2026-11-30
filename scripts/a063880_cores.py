# Search powerful cores m = prod p^e (every e >= 2) with prod r(p, e) = 2,
# where r(p, e) = sigma(p^e) / (1 + p^e).
#
# Facts used for pruning (all elementary):
#   * r(p, e) is strictly increasing in e, with limit p / (p - 1).
#   * r(p, e) - 1 lies in [p / (p^2 + 1), 1 / (p - 1)) for e >= 2.
# So when the remaining ratio is t, the last prime p satisfies
#   p / (p^2 + 1) <= t - 1 < 1 / (p - 1),
# which pins p to a window of width about 1 just below 1 + 1/(t - 1).
# Middle levels: exponents are capped at EMAX (this is the non-rigorous part).
import math
import sys
from fractions import Fraction as F

K = int(sys.argv[1])
EMAX = int(sys.argv[2])
ODD_ONLY = len(sys.argv) > 3 and sys.argv[3] == "odd"


def isprime(n):
    if n < 2:
        return False
    if n % 2 == 0:
        return n == 2
    d = 3
    while d * d <= n:
        if n % d == 0:
            return False
        d += 2
    return True


def r(p, e):
    return F(p ** (e + 1) - 1, (p - 1) * (p ** e + 1))


sols = []
nodes = 0


def last(t, start, chosen):
    """Find all prime powers p^e (p >= start, e >= 2) with r(p, e) == t exactly."""
    s = t - 1
    if s <= 0:
        return
    hi = 1 + 1 / s  # p < 1 + 1/(t-1)
    lo = max(start, int(math.floor(1 / s - s)) - 1)
    p = max(lo, 2)
    while p < hi:
        if isprime(p) and not (ODD_ONLY and p == 2) and p / (p * p + 1) <= s:
            e = 2
            while True:
                v = r(p, e)
                if v == t:
                    sols.append(chosen + [(p, e)])
                if v >= t:
                    break
                e += 1
        p += 1


def dfs(P, start, left, chosen):
    global nodes
    nodes += 1
    t = F(2) / P
    if left == 1:
        last(t, start, chosen)
        return
    p = start
    while True:
        # all `left` remaining ratios are < q/(q-1) <= p/(p-1) for primes q >= p
        if F(p, p - 1) ** left <= t:
            break
        if isprime(p) and not (ODD_ONLY and p == 2):
            for e in range(2, EMAX + 1):
                v = r(p, e)
                if v >= t:
                    break
                dfs(P * v, p + 1, left - 1, chosen + [(p, e)])
        p += 1


for k in range(1, K + 1):
    sols.clear()
    dfs(F(1), 2, k, [])
    print(f"k={k} EMAX={EMAX} odd_only={ODD_ONLY}: {len(sols)} solution(s), {nodes} nodes")
    for s in sols:
        print("   ", s, "m =", math.prod(p ** e for p, e in s))
    sys.stdout.flush()
