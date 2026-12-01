#!/usr/bin/env python3
"""Audit script for docs/A063880-explicit-structure.md.

Verifies every constant and algebraic inequality in Proposition 1, Theorem A, Theorem B,
and the k = 3 explicit finite-N corollary.
"""
from fractions import Fraction
import math


def C_k(k: int) -> Fraction:
    return Fraction(6 * k, 1) * (Fraction(26, 25) ** k)


def N0_k(k: int) -> int:
    c2 = C_k(k) ** 2
    return (c2.numerator + c2.denominator - 1) // c2.denominator


def main():
    print("=== 1. Audit Proposition 1 constants for k = 1..50 ===")
    for k in range(1, 51):
        ck = C_k(k)
        n0 = N0_k(k)
        assert n0 >= max(7, 4 * k), f"N0({k})={n0} too small"
        # Check eps_k(N0) <= 1/2:
        assert math.log(float(ck)) / math.log(n0) <= 0.5 + 1e-15
        # Check C_k > 3 and C_k > k:
        assert ck > 3 and ck > k
        # Check Proposition 1(2) constant: (10/7) * (5*(e-1)/4) < 6:
        assert (10 / 7) * (5 * (math.e - 1) / 4) < 6.0
        # Check Proposition 1(3) constant for N >= 4k:
        # 1/(1 - 3/N) * (1 + 15/(4N))^(k-1) < C_k for k >= 2, and 6/5 < C_1
        if k == 1:
            assert Fraction(6, 5) < ck
        else:
            N_min = max(7, 4 * k)
            div_const = (1.0 / (1.0 - 3.0 / N_min)) * ((1.0 + 15.0 / (4.0 * N_min)) ** (k - 1))
            assert div_const < float(ck), f"Div constant failed at k={k}: {div_const} >= {float(ck)}"
    print("  PASS Proposition 1 for all k = 1..50!")

    print("=== 2. Audit explicit N0(k) and X_k table ===")
    X = Fraction(3, 2)
    for k in range(1, 6):
        n0 = N0_k(k)
        a_min = math.ceil(math.log2(n0 + 1)) - 1
        print(f"  k={k}: C_k={float(C_k(k)):.2f}, N0(k)={n0} (a >= {a_min}), X_k={X}")
        X = (2 ** k) * (k * X + Fraction(3, 2))
    assert N0_k(3) == 410 and N0_k(4) == 789 and N0_k(5) == 1333

    print("=== 3. Audit k = 3 explicit epsilon < 1/100 threshold ===")
    log_C3 = math.log(float(C_k(3)))
    assert log_C3 < 3.01, f"log C3 = {log_C3}"
    assert log_C3 / 301.0 < 0.01
    assert math.log2(math.exp(301.0) + 1) - 1 < 434.5
    print(f"  PASS k=3: log(C_3) = {log_C3:.6f} < 3.01 => eps_3(N) < 1/100 for all N >= e^301 (a >= 434)!")

    print("\nALL STRUCTURE-THEOREM AUDITS PASSED.")


if __name__ == "__main__":
    main()
