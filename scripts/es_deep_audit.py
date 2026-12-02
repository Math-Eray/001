#!/usr/bin/env python3
"""
Deep audit of the Gauss-Composition / Quadratic-Form Type I families:
1. Check P2(k, t, C) = 8*C*((4k-1)*t - k^2) - (4k-1)  [B=2, eps=-1]
2. Check unconstrained P2+(m, s, C) = 8*C*((8m-1)*(m+s) - 4*m^2) - (8m-1)  [always 1 mod 8, always D>0]
3. Check F_NP(B, k, eps, t, C) for 2 <= B <= 12 up to 200,000.
4. Check Salez mod-9240 surviving 34 classes (including the 4 non-square survivors 2041, 2521, 3361, 5161).
5. Check whether ANY integer n = 1 mod 24 (non-square) below 50,000 fails Ghermoul p2 (B=1) while being hit by P2 (B=2)!
6. Check the exact Non-Split Quadratic Obstruction subcase (deg B >= 3 cancellation) symbolically/numerically.
"""
import math
from fractions import Fraction

def sieve_primes(limit):
    is_p = bytearray(b'\x01') * (limit + 1)
    is_p[0] = is_p[1] = 0
    for i in range(2, int(limit**0.5) + 1):
        if is_p[i]:
            is_p[i*i:limit+1:i] = b'\x00' * len(is_p[i*i:limit+1:i])
    return [i for i in range(2, limit + 1) if is_p[i]]

def divisors(n):
    divs = []
    for i in range(1, math.isqrt(n) + 1):
        if n % i == 0:
            divs.append(i)
            if i * i != n:
                divs.append(n // i)
    return divs

def hit_P2(n, max_k=40):
    """Test P2(k,t,C) = 8*C*((4k-1)*t - k^2) - (4k-1) with k>=1, D=(4k-1)t-k^2>0, C>=1."""
    for k in range(1, max_k + 1):
        F = 4 * k - 1
        if (n + F) % 8 != 0:
            continue
        M = (n + F) // 8
        target = (-k * k) % F
        for D in divisors(M):
            if D % F == target:
                t = (D + k * k) // F
                if t >= 1:
                    C = M // D
                    return (k, t, C, F, D)
    return None

def hit_P2_unconstrained(n, max_m=40):
    """Test P2+(m,s,C) = 8*C*((8m-1)*(m+s) - 4*m^2) - (8m-1) with m>=1, s>=0, C>=1."""
    for m in range(1, max_m + 1):
        F = 8 * m - 1
        if (n + F) % 8 != 0:
            continue
        M = (n + F) // 8
        Dmin = (8 * m - 1) * m - 4 * m * m  # 4m^2 - m
        target = Dmin % F
        for D in divisors(M):
            if D >= Dmin and D % F == target:
                s = (D - Dmin) // F
                C = M // D
                return (m, s, C, F, D)
    return None

def hit_B1_ghermoul_p2(n):
    """Exact check whether n = C*(F*E - 1) - F for some C>=1, F,E = 3 mod 4 (Type I, B=1)."""
    # n + C = F*(C*E - 1). Since F>=3, E>=3 => C*E-1 >= 3C-1 => n+C >= 3(3C-1) => 8C <= n+3
    limit_C = (n + 3) // 8
    for C in range(1, limit_C + 1):
        val = n + C
        for F in divisors(val):
            if F % 4 == 3:
                q = val // F
                if (q + 1) % C == 0:
                    E = (q + 1) // C
                    if E % 4 == 3:
                        return (C, F, E)
    return None

# 1. Test non-square composites n = 1 mod 24 <= 5000 failing B=1 vs hit by P2
print("=== 1. Non-square integers n = 1 mod 24 <= 10000: B=1 (Ghermoul p2) misses ===")
b1_misses = []
b1_miss_p2_hit = []
for n in range(25, 10001, 24):
    r = math.isqrt(n)
    if r * r == n:
        continue
    if hit_B1_ghermoul_p2(n) is None:
        b1_misses.append(n)
        p2 = hit_P2(n, max_k=100)
        if p2:
            b1_miss_p2_hit.append((n, p2))
print(f"Non-square n=1 mod 24 <= 10000 missing Ghermoul p2 (B=1): {len(b1_misses)}: {b1_misses[:20]}")
print(f"Of those, HIT by our P2 (B=2) family: {len(b1_miss_p2_hit)}: {b1_miss_p2_hit[:10]}")

# 2. Check unconstrained P2+(m, s, C) on primes p = 1 mod 24 <= 200,000
print("\n=== 2. Unconstrained P2+(m,s,C) and P2(k,t,C) on primes p = 1 mod 24 <= 200,000 ===")
primes = [p for p in sieve_primes(200000) if p % 24 == 1]
mordell_hard = {1, 121, 169, 289, 361, 529}
nonsq_9240 = {2041, 2521, 3361, 5161}

def is_dahan_c7_blind(p):
    if p % 7 not in (1, 2, 4):
        return False
    n = (p + 7) // 4
    d = 2
    while d * d <= n:
        if n % d == 0:
            if d % 7 in (3, 5, 6):
                return False
            while n % d == 0:
                n //= d
        d += 1
    return not (n > 1 and n % 7 in (3, 5, 6))

def is_oblath_blind(p):
    n = (p + 1) // 2
    d = 3
    while d * d <= n:
        if n % d == 0:
            if d % 4 == 3:
                return False
            while n % d == 0:
                n //= d
        d += 2
    return not (n > 1 and n % 4 == 3)

tot = len(primes)
p2_hit = p2plus_hit = 0
mh_tot = mh_p2 = mh_p2plus = 0
tr_tot = tr_p2 = tr_p2plus = 0
ns_tot = ns_p2 = ns_p2plus = 0

for p in primes:
    h2 = hit_P2(p, max_k=40) is not None
    h2p = hit_P2_unconstrained(p, max_m=40) is not None
    if h2: p2_hit += 1
    if h2p: p2plus_hit += 1
    mh = (p % 840) in mordell_hard
    tr = mh and is_oblath_blind(p) and is_dahan_c7_blind(p)
    ns = (p % 9240) in nonsq_9240
    if mh:
        mh_tot += 1
        if h2: mh_p2 += 1
        if h2p: mh_p2plus += 1
    if tr:
        tr_tot += 1
        if h2: tr_p2 += 1
        if h2p: tr_p2plus += 1
    if ns:
        ns_tot += 1
        if h2: ns_p2 += 1
        if h2p: ns_p2plus += 1

print(f"All p=1 mod 24 <= 200k (N={tot}):")
print(f"  P2 (k<=40):  {p2_hit}/{tot} ({100*p2_hit/tot:.2f}%)")
print(f"  P2+(m<=40):  {p2plus_hit}/{tot} ({100*p2plus_hit/tot:.2f}%)")
print(f"Mordell-hard (N={mh_tot}):")
print(f"  P2 (k<=40):  {mh_p2}/{mh_tot} ({100*mh_p2/mh_tot:.2f}%)")
print(f"  P2+(m<=40):  {mh_p2plus}/{mh_tot} ({100*mh_p2plus/mh_tot:.2f}%)")
print(f"Triple-blind: Mordell-hard + Oblath-blind + Dahan c=7-blind (N={tr_tot}):")
print(f"  P2 (k<=40):  {tr_p2}/{tr_tot} ({100*tr_p2/tr_tot:.2f}%)")
print(f"  P2+(m<=40):  {tr_p2plus}/{tr_tot} ({100*tr_p2plus/tr_tot:.2f}%)")
print(f"Salez mod-9240 4 non-square survivors (N={ns_tot}):")
print(f"  P2 (k<=40):  {ns_p2}/{ns_tot} ({100*ns_p2/ns_tot:.2f}%)")
print(f"  P2+(m<=40):  {ns_p2plus}/{ns_tot} ({100*ns_p2plus/ns_tot:.2f}%)")

# 3. Check all 14 wild primes in P2+ (unconstrained!)
WILD_PRIMES = [
    409, 577, 5569, 9601, 23929, 83449, 102001, 329617,
    712321, 1134241, 1724209, 1726201, 5212561, 8813281
]
print("\n=== 3. Wild primes in P2+(m, s, C) (unconstrained m>=1, s>=0, C>=1) ===")
wp_hits = 0
for p in WILD_PRIMES:
    res = hit_P2_unconstrained(p, max_m=100)
    if res:
        wp_hits += 1
        m, s, C, F, D = res
        print(f"  p={p:8d}: HIT m={m:2d}, s={s:5d}, C={C:6d} (F={F}, D={D})")
    else:
        print(f"  p={p:8d}: MISS in P2+ (m<=100)")
print(f"Wild primes hit by unconstrained P2+ alone: {wp_hits}/{len(WILD_PRIMES)}")
