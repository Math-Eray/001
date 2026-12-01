#!/usr/bin/env python3
"""Independent audit of all algebraic & numerical lemmas in docs/A063880-sparsity.md (Route 3)."""
import math
from fractions import Fraction


def audit_monotonicity_identity():
    """Verify (1 + t^e)^2 f_e'(t) = sum_{k=1}^{e-1} k t^{k-1} (1 - t^{2(e-k)}) > 0 identically."""
    for e in [2, 3, 4, 5, 6, 7, 10, 15, 25]:
        for t in [Fraction(1, 2), Fraction(1, 3), Fraction(1, 5), Fraction(2, 3), Fraction(7, 11)]:
            num = sum(t**k for k in range(1, e))
            dnum = sum(k * t**(k - 1) for k in range(1, e))
            den = 1 + t**e
            dden = e * t**(e - 1)
            lhs = dnum * den - num * dden
            rhs = sum(k * t**(k - 1) * (1 - t**(2 * (e - k))) for k in range(1, e))
            assert lhs == rhs and rhs > 0, (e, t, lhs, rhs)
    print("PASS Lemma 1: exact derivative identity for strict monotonicity of q -> r(q, e).")


def audit_mod12_and_hensel():
    """Verify mod-12 decoupling and Hensel root counts (2 roots mod l^k for l == 5, 7 mod 12)."""
    N = 30000
    is_p = bytearray([1]) * (N + 1)
    is_p[0:2] = b"\x00\x00"
    for i in range(2, math.isqrt(N) + 1):
        if is_p[i]:
            is_p[i * i : N + 1 : i] = bytearray(len(range(i * i, N + 1, i)))
    primes = [i for i in range(3, N + 1) if is_p[i]]

    def part_mod12(val: int, rem: int) -> int:
        prod = 1
        while val % 2 == 0:
            val //= 2
        for d in primes:
            if d * d > val:
                break
            if val % d == 0:
                pw = 1
                while val % d == 0:
                    val //= d
                    pw *= d
                if d % 12 == rem:
                    prod *= pw
        if val > 1 and val % 12 == rem:
            prod *= val
        return prod

    # 1. Mod-12 decoupling
    for p in primes[:500]:
        assert part_mod12(p * p + p + 1, 5) == 1
        assert part_mod12(p * p + 1, 7) == 1
    print("PASS Lemma 3: mod-12 decoupling verified on first 500 odd primes.")

    # 2. Hensel root counts mod l^k (k = 1, 2, 3) for small l == 5, 7 mod 12
    for l in [p for p in primes if p < 50 and p % 12 == 5]:
        for k in (1, 2, 3):
            mod = l**k
            roots = sum(1 for x in range(mod) if (x * x + 1) % mod == 0)
            assert roots == 2, (l, k, roots)
    for l in [p for p in primes if p < 50 and p % 12 == 7]:
        for k in (1, 2, 3):
            mod = l**k
            roots = sum(1 for x in range(mod) if (x * x + x + 1) % mod == 0)
            assert roots == 2, (l, k, roots)
    print("PASS Lemma 4 (Hensel): exact root count = 2 mod l^k for l == 5, 7 (mod 12).")

    # 3. Convergence diagnostics for weighted reciprocal prime sum
    sigma = 1.0 / 24.0
    s_plain = s_w = s_both1 = 0.0
    for p in primes:
        A = part_mod12(p * p + 1, 5)
        B = part_mod12(p * p + p + 1, 7)
        s_plain += 1.0 / p
        s_w += 1.0 / (p * ((A * B) ** sigma))
        if A == 1 and B == 1:
            s_both1 += 1.0 / p
        if p in (997, 9973, 29989):
            print(f"  p <= {p:5d}: sum(1/p)={s_plain:.4f}, weighted={s_w:.4f}, A=B=1={s_both1:.4f}")

    # 4. Verify Theorem 2 m-sum convergence exponent: -1/2 + 2*sigma + 1/3 - 1 = -13/12 < -1
    exp_m = Fraction(-1, 2) + 2 * Fraction(1, 24) + Fraction(1, 3) - 1
    assert exp_m == Fraction(-13, 12) and exp_m < -1
    print(f"PASS Theorem 2: cubefull m-sum exponent = {exp_m} < -1 (converges to O(1)).")


if __name__ == "__main__":
    audit_monotonicity_identity()
    audit_mod12_and_hensel()
    print("\nALL ROUTE-3 SPARSITY AUDITS PASSED.")
