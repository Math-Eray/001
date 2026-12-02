#!/usr/bin/env python3
"""
Diagnostic exploration of Erdős-Straus coverage gaps for primes p ≡ 1 (mod 24):
1. Mordell's 6 hard classes mod 840: {1, 121, 169, 289, 361, 529}.
2. Salez's 7 modular equations at small moduli (5, 7, 11, 13, 17, 19, 23).
3. Type I u=1 (Ghermoul p2 / Bello-Hernández P) blind spot?
4. Type II a=1 (Xu/Dahan wild primes) blind spot & their Type I / Type II solutions.
5. Dahan's c=7 blind spot primes.
6. Testing genuinely new algebraic mechanisms:
   - Shifted quadratic/norm families (Type I via Brahmagupta-Fibonacci 4 D B^2 + 1 = F E)
   - Multi-parameter Type I with u >= 2
   - Missing quadratic non-residue classes mod 11, 13, 17 (can finite/infinite families cover them?)
   - Higher-order polynomial / Pell / norm-form families.
"""
import math

def is_prime(n):
    if n < 2: return False
    if n % 2 == 0: return n == 2
    if n % 3 == 0: return n == 3
    i = 5
    while i * i <= n:
        if n % i == 0 or n % (i + 2) == 0:
            return False
        i += 6
    return True

def divisors(n):
    small, large = [], []
    i = 1
    while i * i <= n:
        if n % i == 0:
            small.append(i)
            if i != n // i:
                large.append(n // i)
        i += 1
    return small + large[::-1]

# 1. Check Type I u=1 (Ghermoul p2 / Bello-Hernández P):
# p = 4*z*(4*x*y - x - y) - (4*x - 1)  <=>  exists f = 4x-1, e = 4y-1 such that
# 4d = ef - 1 and 4d | p + f  <=>  (ef - 1) | (p + f)  with e, f ≡ 3 (mod 4)
# Equivalently: exists f ≡ 3 (mod 4) (f <= p? Wait: 4z*d = p+f, d = (ef-1)/4 >= 2,
# actually 4*1*d >= 8 so f can be larger! Wait: d = (ef-1)/4 = 4xy-x-y, z >= 1 =>
# p + f = 4 z d => p = z(ef - 1) - f = f(ze - 1) - z.
# Notice! p + z = f(ze - 1) with f ≡ 3 (mod 4), e ≡ 3 (mod 4), z >= 1!
# Wait: since e >= 3, z >= 1 => ze - 1 >= 2 and f >= 3, so p >= 3(3z - 1) - z = 8z - 3 => z <= (p+3)/8!
# THAT MAKES TESTING TYPE I u=1 EXACT AND FAST!
def has_type1_u1(p):
    # p + z = f * (z*e - 1), with z >= 1, e >= 3, e ≡ 3 (mod 4), f >= 3, f ≡ 3 (mod 4)
    # Wait: z*e - 1 divides p + z, and quotient f ≡ 3 (mod 4), and e ≡ 3 (mod 4).
    zmax = (p + 3) // 8
    for z in range(1, zmax + 1):
        m = p + z
        # check divisors q = z*e - 1 of m with q + 1 divisible by z and (q+1)/z ≡ 3 (mod 4) and (m/q) ≡ 3 (mod 4)
        for q in divisors(m):
            if q >= 2 and (q + 1) % z == 0:
                e = (q + 1) // z
                if e >= 3 and e % 4 == 3:
                    f = m // q
                    if f >= 3 and f % 4 == 3:
                        return (z, (f + 1)//4, (e + 1)//4)
    return None

# 2. Check Type II a=1 (hyperbolic / Xu tame):
# p = 4*alpha*u*v - u - v <=> exists u >= 1, divisor s | p + u with s ≡ -1 (mod 4u)
def has_type2_a1(p):
    umax = (p + 1) // 3
    for u in range(1, umax + 1):
        m = p + u
        mod = 4 * u
        for s in divisors(m):
            if s % mod == mod - 1:
                return (u, (s + 1) // mod, m // s)
    return None

# 3. Check ALL solutions for the first few wild primes (both Type I and Type II)
wild_primes = [409, 577, 5569, 9601, 23929, 83449, 102001, 329617, 712321,
               1134241, 1724209, 1726201, 5212561, 8813281]

print("=== Checking Ghermoul p2 (Type I u=1) on all primes p ≡ 1 (mod 24), p <= 100000 ===")
missed_t1_u1 = []
for p in range(25, 100000, 24):
    if is_prime(p):
        if has_type1_u1(p) is None:
            missed_t1_u1.append(p)
print("Primes p ≡ 1 (mod 24), p < 10^5 missed by Type I u=1:", missed_t1_u1)

print("\n=== Checking Type I u=1 on the 14 wild primes ===")
for p in wild_primes[:10]:
    res = has_type1_u1(p)
    print(f"p = {p} (mod 840 = {p % 840}): Type I u=1 -> {res}")

# 4. Check Salez's 7 modular equations for a prime modulus q (with n ≡ 1 mod 24)
# Actually let's check which residue classes mod q are covered by Salez's 7 equations
# when modulus divides 24*q!
def salez_S_q(q):
    # Check for each r in 0..q-1 (actually n ≡ 1 mod 24, n ≡ r mod q -> N = 24*q)
    # Wait: let's check Salez Prop. 3 directly for p(t) = 24*q*t + n0
    # Easier: for fixed M = 24*q, check which residues n0 mod M (with n0 ≡ 1 mod 24)
    # satisfy one of Salez's 7 equations with divisor of M!
    M = 24 * q
    covered = set([0])  # 0 mod q is composite
    # Equations:
    # (14a): B + pC ≡ 0 (mod 4BCD-1), where 4BCD-1 | M
    # (14b): p + E ≡ 0 (mod 4AB), E | A+B, where 4AB | M
    # (14c): p + E + 4B^2 D ≡ 0 (mod 4BDE), where 4BDE | M
    # (15a): pE + 1 ≡ 0 (mod 4AB), E | A+B, where 4AB | M
    # (15b): p + F ≡ 0 (mod 4BC), pB + C ≡ 0 (mod F), where lcm(4BC, F) | M
    # (15c): p + F ≡ 0 (mod 4BD), F | 4B^2D + 1, where 4BD | M
    # (15d): p + F ≡ 0 (mod 4CD), p^2 + 4C^2D ≡ 0 (mod F), where lcm(4CD, F) | M
    divsM = divisors(M)
    for n0 in range(1, M, 24):
        r = n0 % q
        if r in covered:
            continue
        ok = False
        # 14a: m = 4BCD - 1 | M => m ≡ 3 (mod 4)
        for m in divsM:
            if m % 4 == 3:
                k = (m + 1) // 4
                for B in divisors(k):
                    for C in divisors(k // B):
                        if (B + n0 * C) % m == 0:
                            ok = True; break
                    if ok: break
            if ok: break
        if ok: covered.add(r); continue
        # 14b & 15a: 4AB | M
        for d4 in divsM:
            if d4 % 4 == 0:
                ab = d4 // 4
                for A in divisors(ab):
                    B = ab // A
                    if math.gcd(A, B) == 1:
                        for E in divisors(A + B):
                            if (n0 + E) % d4 == 0 or (n0 * E + 1) % d4 == 0:
                                ok = True; break
                    if ok: break
            if ok: break
        if ok: covered.add(r); continue
        # 14c: 4BDE | M
        for d4 in divsM:
            if d4 % 4 == 0:
                bde = d4 // 4
                for B in divisors(bde):
                    for D in divisors(bde // B):
                        E = bde // (B * D)
                        if (n0 + E + 4 * B * B * D) % d4 == 0:
                            ok = True; break
                    if ok: break
            if ok: break
        if ok: covered.add(r); continue
        # 15b: 4BC | M, F | M, gcd(4BC, F) = 1? Wait: gcd(4BCD, F)=1 => gcd(4BC, F)=1
        for d4 in divsM:
            if d4 % 4 == 0:
                bc = d4 // 4
                for B in divisors(bc):
                    C = bc // B
                    if math.gcd(B, C) == 1:
                        for F in divsM:
                            if math.gcd(d4, F) == 1 and (n0 + F) % d4 == 0 and (n0 * B + C) % F == 0:
                                ok = True; break
                    if ok: break
            if ok: break
        if ok: covered.add(r); continue
        # 15c: 4BD | M, F | 4B^2D + 1, p + F ≡ 0 (mod 4BD)
        for d4 in divsM:
            if d4 % 4 == 0:
                bd = d4 // 4
                for B in divisors(bd):
                    D = bd // B
                    val = 4 * B * B * D + 1
                    for F in divisors(val):
                        if (n0 + F) % d4 == 0:
                            ok = True; break
                    if ok: break
            if ok: break
        if ok: covered.add(r); continue
        # 15d: 4CD | M, F | M, p + F ≡ 0 (mod 4CD), p^2 + 4C^2D ≡ 0 (mod F)
        for d4 in divsM:
            if d4 % 4 == 0:
                cd = d4 // 4
                for C in divisors(cd):
                    D = cd // C
                    if math.gcd(C, D) == 1:
                        for F in divsM:
                            if math.gcd(d4, F) == 1 and (n0 + F) % d4 == 0 and (n0 * n0 + 4 * C * C * D) % F == 0:
                                ok = True; break
                    if ok: break
            if ok: break
        if ok: covered.add(r); continue
    return sorted(covered)

print("\n=== Salez S_q vs Quadratic Non-Residues mod q ===")
for q in [5, 7, 11, 13, 17, 19, 23]:
    sq = salez_S_q(q)
    qrs = set((x * x) % q for x in range(1, q))
    qnrs = sorted(set(range(1, q)) - qrs)
    missed_qnrs = [r for r in qnrs if r not in sq]
    print(f"q={q:2d}: S_q = {sq} | QNRs = {qnrs} | MISSED QNRs = {missed_qnrs}")
