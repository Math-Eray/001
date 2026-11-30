"""Rigorous search: exponent tuples of k primes >= PMIN (all exponents >= 2) with
prod r(p, e) = T exactly, for a fixed rational target T > 1.

Same method as a063880_oddk.py (which is the case T = 2, PMIN = 3): primes are
bounded by size, or by an exact gap certificate showing that the first ratios
cannot approach T from below; exponents are then settled by a063880_verify.solve.

Usage: python3 a063880_target.py K NUM DEN PMIN
Example (the branch v_2 = 2, v_3 = 2 of A063880): python3 a063880_target.py 3 100 91 11
"""
import os
import sys
from fractions import Fraction as F

sys.path.insert(0, os.path.dirname(__file__))
import a063880_verify as V  # noqa: E402
from a063880_oddk import L, next_primes  # noqa: E402


def gap_threshold(first, m, T):
    def clear(P):
        V.steps = 0
        w = V.can(T / L(P) ** m, T, first)
        if w is None:
            return True
        prod = 1
        for q, e in zip(first, w):
            prod *= V.r(q, e)
        if prod == T:
            raise RuntimeError(f"solution with fewer primes: {first} {w}")
        return False

    P = first[-1] + 2
    while not clear(P):
        P *= 2
    lo, hi = P // 2, P
    while hi - lo > 1:
        mid = (lo + hi) // 2
        if mid > first[-1] and clear(mid):
            hi = mid
        else:
            lo = mid
    return hi


def search(k, T, pmin):
    found, count = [], [0]

    def rec(first):
        j = len(first)
        if j == k:
            count[0] += 1
            V.steps = 0
            for e in V.solve(T, list(first), []):
                found.append((tuple(first), e))
            return
        m = k - j
        Lf = 1
        for q in first:
            Lf *= L(q)
        bound = gap_threshold(first, m, T) if (first and Lf >= T) else None
        for p in next_primes(first[-1] if first else pmin - 1):
            if p < pmin:
                continue
            if Lf * L(p) ** m <= T:
                break
            if bound is not None and p >= bound:
                break
            rec(first + [p])

    rec([])
    return found, count[0]


if __name__ == "__main__":
    k, num, den, pmin = map(int, sys.argv[1:5])
    found, n = search(k, F(num, den), pmin)
    print(f"k={k} T={num}/{den} pmin={pmin}: {n} prime tuples, solutions {found}")
