"""Finite checks for the theorem 'no even three-prime core 2^a q^b s^c' (docs/A063880.md).

1. Identities used in the proof, tested on random inputs.
2. The exceptional ranges of case (i): exponent-5 prime P <= 31 paired with an exponent-3 prime.
   N is forced by the equation: N = 3UV / (sigma(q^b) sigma(s^c) - UV).
"""
import random
from fractions import Fraction as F
from math import isqrt

sig = lambda p, e: (p ** (e + 1) - 1) // (p - 1)
isprime = lambda n: n > 1 and all(n % k for k in range(2, isqrt(n) + 1))


def identities(trials=20000):
    ok = True
    for _ in range(trials):
        q = random.randint(3, 200); b = random.randint(2, 9)
        s = random.randint(3, 200); c = random.randint(2, 9); N = random.randint(1, 999)
        U = 1 + q ** b; al = sig(q, b) - U; V = 1 + s ** c; be = sig(s, c) - V
        A = N * sig(q, b); B = (N + 3) * U; D = B - A; d = 3 * (q - 1) - N; K0 = (3 * q - d) * (q - 1)
        ok &= d * B == (3 * q - d) * ((q - 1) * D - (q + 1) * N)
        ok &= d * V * D - (K0 - d) * D * be + (3 * q - d) * (q + 1) * N * be == d * (D * V - A * be)
    for s in range(2, 60):
        for c in range(3, 12):
            V = 1 + s ** c; be = sig(s, c) - V
            ok &= F(V, be) == s - 1 + F(s * s - 1, s ** c - s)
    return ok


def N_of(q, b, s, c):
    U = 1 + q ** b; V = 1 + s ** c; S = sig(q, b) * sig(s, c)
    if S <= U * V or (3 * U * V) % (S - U * V):
        return None
    return 3 * U * V // (S - U * V)


def divisors(x):
    fac, f = {}, 2
    while f * f <= x:
        while x % f == 0:
            fac[f] = fac.get(f, 0) + 1; x //= f
        f += 1
    if x > 1:
        fac[x] = fac.get(x, 0) + 1
    divs = [1]
    for p, e in fac.items():
        divs = [d * p ** k for d in divs for k in range(e + 1)]
    return divs


def exceptional():
    sols = []
    for q in [p for p in range(5, 32) if isprime(p)]:          # q^5 s^3, s | D(delta)
        U = 1 + q ** 5; al = sig(q, 5) - U
        cand = set()
        for d in range(1, 3 * q):
            N = 3 * (q - 1) - d
            if N < 1:
                break
            D = 3 * U - N * al
            if D > 0:
                cand.update(x for x in divisors(D) if x > q)
        sols += [("q^5 s^3", q, s, N_of(q, 5, s, 3)) for s in cand if N_of(q, 5, s, 3)]
    for s in [p for p in range(7, 32) if isprime(p)]:          # q^3 s^5, q < s <= 31
        for q in [p for p in range(5, s) if isprime(p)]:
            if N_of(q, 3, s, 5):
                sols.append(("q^3 s^5", q, s, N_of(q, 3, s, 5)))
    return sols


if __name__ == "__main__":
    print("identities hold:", identities())
    print("solutions in exceptional ranges:", exceptional())
