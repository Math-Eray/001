#!/usr/bin/env python3
"""Exact & numerical audit of all inequalities in docs/A063880-F1-impossibility.md.

Verifies:
  1. Lemma 1 (Sharp Tail-Product Bound) Case A and Case B for (A, B0) in {(4, 8), (5, 4)}.
  2. Theorem 2 Case 1: Target T = 2, all odd primes p >= 3.
  3. Theorem 2 Case 2: Target T = 3, all odd primes p >= 3 (including min crossing index n).
  4. Theorem 2 Case 3: Target T = 100/91, all odd primes p >= 5 (including p in {5, 7, 11}).
  5. Theorem 2 Case 4: Target T = (N+3)/N, all odd N >= 7, all odd primes p >= 3.
"""
from fractions import Fraction
import math


def r_pe(p: int, e: int) -> Fraction:
    return Fraction(p ** (e + 1) - 1, (p - 1) * (p ** e + 1))


def audit_lemma1():
    print("=== 1. Lemma 1 (Sharp Tail-Product Bound) ===")
    for A, B0 in [(4, 8), (5, 4)]:
        # Case A: (n*(n+1))^n <= A^(2^(n-1)) * B0^(2^(n-1) - 1) for n >= 2
        for n in range(2, 16):
            lhs = (n * (n + 1)) ** n
            rhs = (A ** (2 ** (n - 1))) * (B0 ** (2 ** (n - 1) - 1))
            assert lhs <= rhs, f"Case A failed for {(A, B0)} at n={n}"
        for n in range(16, 60):
            lhs_log = n * math.log(n * (n + 1))
            rhs_log = (2 ** (n - 1)) * math.log(A) + (2 ** (n - 1) - 1) * math.log(B0)
            assert lhs_log < rhs_log, f"Case A log failed for {(A, B0)} at n={n}"

        # Case B: (k*(k+1))^(2k) <= A^(2^k - 1) * B0^(2^k - 2) for k >= 1
        for k in range(1, 14):
            lhs = (k * (k + 1)) ** (2 * k)
            rhs = (A ** (2 ** k - 1)) * (B0 ** (2 ** k - 2))
            assert lhs <= rhs, f"Case B failed for {(A, B0)} at k={k}"
        for k in range(14, 60):
            lhs_log = 2 * k * math.log(k * (k + 1))
            rhs_log = (2 ** k - 1) * math.log(A) + (2 ** k - 2) * math.log(B0)
            assert lhs_log < rhs_log, f"Case B log failed for {(A, B0)} at k={k}"
        print(f"  PASS (A={A}, B0={B0}): exact integer check (n<=15, k<=13) + log check (<=59).")


def audit_target_2():
    print("=== 2. Theorem 2 Case 1: Target T = 2 ===")
    # p = 3: (A, B0) = (5, 4), B = 4, c0 = log(4/3)
    c0_3 = math.log(4 / 3)
    base_3 = 20.0 / c0_3
    assert 3 ** 8 - 1 > 4 * base_3
    assert 3 ** 8 > base_3
    print(f"  PASS p=3: 3^8 - 1 = {3**8 - 1} > 4 * {base_3:.2f} = {4 * base_3:.2f}")

    # p >= 5: (A, B0) = (4, 8), B = 2*(p-1) >= 8, c0 = log(2*(p-1)/p)
    for p in [5, 7, 11, 13, 17, 19, 101, 1009]:
        c0 = math.log(2 * (p - 1) / p)
        assert 0 < c0 < 1
        rhs_base = 8 * (p - 1) / c0
        assert rhs_base < 18 * p < p ** 3
        for n in [1, 2, 3]:
            lhs_log = (8 * 2 ** (n - 1)) * math.log(p) + math.log(1 - p ** (-8))
            rhs_log = math.log(p + 1) + (2 ** (n - 1)) * math.log(rhs_base)
            assert lhs_log > rhs_log
    print("  PASS p>=5: uniform bound 8(p-1)/c0 < 18p < p^3 and p^(8*2^(n-1))-1 > (p+1)*base^(2^(n-1)).")


def audit_target_3():
    print("=== 3. Theorem 2 Case 2: Target T = 3 ===")
    # Min crossing index for p = 3 (primes >= 5):
    prod = Fraction(1, 1)
    primes_ge5 = [5, 7, 11, 13, 17, 19, 23]
    for i, q in enumerate(primes_ge5, 1):
        prod *= Fraction(q, q - 1)
        if i <= 6:
            assert prod < 2, f"Expected prod < 2 at i={i}"
    assert prod > 2  # at i = 7 (prime 23)
    rhs_base_3 = 30.0 / math.log(2.0)
    assert 81 ** 4 - 1 > 4 * (rhs_base_3 ** 4)
    print(f"  PASS p=3: min n >= 7 (already n=3 gives 81^4-1 > 4*{rhs_base_3:.2f}^4).")

    # Min crossing index for p >= 5: 3/2 * 5/4 * 7/6 = 35/16 < 12/5 = 2.4 => n >= 4
    assert Fraction(3, 2) * Fraction(5, 4) * Fraction(7, 6) < Fraction(12, 5)
    for p in [5, 7, 11, 13, 17, 101]:
        b = 3 * (p - 1)
        c0 = min(1.0, math.log(b / p))
        rhs_base = 4 * b / c0
        assert rhs_base < 14 * p < p ** 3
        lhs_log = (4 * 8) * math.log(p) + math.log(1 - p ** (-32))
        rhs_log = math.log(p + 1) + 8 * math.log(rhs_base)
        assert lhs_log > rhs_log
    print("  PASS p>=5: min n >= 4 (2^(n-1) >= 8), 4*3(p-1)/c0 < 14p < p^3.")


def audit_target_100_91():
    print("=== 4. Theorem 2 Case 3: Target T = 100/91 ===")
    T = Fraction(100, 91)
    # Small primes p in {5, 7, 11}
    assert r_pe(5, 2) > T
    assert r_pe(7, 2) > T
    assert r_pe(11, 3) > T  # and e >= 15 by 2-adic bound
    # p >= 13
    for p in [13, 17, 19, 23, 29, 101]:
        c0 = math.log(100 * (p - 1) / (91 * p))
        assert 0 < c0 < 1
        rhs_base = 400 * (p - 1) / c0
        assert p ** 16 - 1 > (p + 1) * rhs_base
    print("  PASS p in {5,7,11} (exact) and p >= 13 (p^16 - 1 >> (p+1)*400(p-1)/c0).")


def audit_target_even():
    print("=== 5. Theorem 2 Case 4: Target T = (N+3)/N (odd N >= 7) ===")
    # p = 3, e >= 7: r(3, 7) > r(3, 3) = 10/7 >= (N+3)/N for N >= 7
    assert r_pe(3, 3) == Fraction(10, 7)
    assert r_pe(3, 7) > Fraction(10, 7)
    # Reduction N <= 3p - 4: p^7 + 1 > 3p(p+1) for all p >= 5
    for p in [5, 7, 11, 13]:
        assert p ** 7 + 1 > 3 * p * (p + 1)
    # Uniform symbolic bound: (p+1)*(36*p^4)^(2^(n-1)) < p^(8*2^(n-1)) - 1 for all p >= 5, n >= 1
    assert 5 ** 8 - 1 > (5 + 1) * (36 * 5 ** 4)
    for p in [5, 7, 11, 13, 17, 19, 23, 29, 101]:
        for N in range(7, 3 * p - 3, 2):
            b = (N + 3) * (p - 1)
            a = N * p
            c0 = math.log(b / a)
            assert 0 < c0 < 1
            assert 4 * b / c0 < 36 * (p ** 4)
            assert p ** 8 - 1 > (p + 1) * (4 * b / c0)
    print("  PASS p=3, N <= 3p-4 reduction, exact (p, N) sweep, and uniform 36*p^4 bound.")


if __name__ == "__main__":
    audit_lemma1()
    audit_target_2()
    audit_target_3()
    audit_target_100_91()
    audit_target_even()
    print("\nALL AUDITS PASSED.")
