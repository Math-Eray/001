"""Lemma A5 (two-last-primes reconstruction) -- exact solver.

Problem: given reduced U = A/B > 1, find all (p,e,q,f), p<q primes >= lower, e,f in {2,3},
with r(p,e) r(q,f) = U.

Lemma A5 (proof in VERIFIED_LEMMAS/A5_two_last.md).  Write r(p,e) = n1/d1 (reduced, n1-d1=p),
D = A-B, G = gcd(A d1, B n1).  Then G = gcd(A,n1) gcd(B,d1) (so G | AB), and with
h(p) := D d1(p) - B p:
     q = h/G,   d2(q) = B n1 / G,   n2(q) = A d1 / G.
Hence p is an integer root of the quartic
     f=2:  F_G(p) = h^2 + G^2 - G B n1(p)            (d2 = q^2+1)
     f=3:  F_G(p) = h^2 - G h + G^2 - G B n1(p)      (d2 = q^2-q+1)
Moreover gcd(A,n1) | n1(p) and gcd(B,d1) | d1(p), so every prime factor of G is admissible for the
polynomial types (mod-12 separation, Lemma A4) -- used only to prune the divisor list; each found
root is verified from scratch.

Two exact strategies:
  'window'  : enumerate primes p in the admissible window, q from Lemma A2.
  'divisor' : enumerate admissible divisors G of A*B with G <= n1(phi)*d1(phi), solve F_G(p)=0 for
              integer p in the window by exact Sturm-sequence root isolation.
Both are complete; the cheaper one is chosen per node.  Cross-validated on random instances.
"""
import sys, os
from fractions import Fraction
from math import gcd, isqrt
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from a063880lib import r, red, mul, div, is_prime_certain, last_prime_reconstruct

def nd(p, e):
    """(n1, d1) polynomials values"""
    if e == 2:
        return p * p + p + 1, p * p + 1
    return p * p + 1, p * p - p + 1

# ---------------------------------------------------------------- window for the smaller prime
def window(U, lower, e_types):
    """Integer interval [lo, hi] containing every possible smaller prime p of a pair (p<q):
    need r(p,e) < U  and  U < r(p,e) r(p',f) <= r(p,3)*r(p+1,3) < (1+1/(p-1))^2 ...
    lo: smallest x > lower with r(x,3) < U is NOT a valid lower bound for e=2, so we use
        r(x,e) < U for the specific e:  x/(d(x)) < D/B.
    hi: U < r(x,3)^2 (r decreasing, q > p)  ->  x <= hi."""
    A, B = U
    D = A - B
    # hi: largest x with r(x,3)^2 > U ; r(x,3)^2 = (x^2+1)^2/(x^2-x+1)^2.  Exact bisection.
    def big(x):
        n, d = nd(x, 3)
        return n * n * B > d * d * A
    lo_x, hi_x = 1, 2
    while big(hi_x):
        hi_x *= 2
    while hi_x - lo_x > 1:
        mid = (lo_x + hi_x) // 2
        if big(mid):
            lo_x = mid
        else:
            hi_x = mid
    hi = lo_x
    return max(lower + 1, 2), hi

# ---------------------------------------------------------------- Sturm root isolation (exact)
def p_trim(a):
    while len(a) > 1 and a[-1] == 0:
        a.pop()
    return a

def p_eval(a, x):
    v = 0
    for c in reversed(a):
        v = v * x + c
    return v

def p_deriv(a):
    return p_trim([i * a[i] for i in range(1, len(a))] or [0])

def p_rem(a, b):
    a = [Fraction(c) for c in a]
    b = [Fraction(c) for c in b]
    while len(a) >= len(b) and any(a):
        c = a[-1] / b[-1]
        sh = len(a) - len(b)
        for i in range(len(b)):
            a[sh + i] -= c * b[i]
        a.pop()
        p_trim(a)
        if not a:
            a = [Fraction(0)]
            break
    return p_trim(a)

def sturm(a):
    seq = [[Fraction(c) for c in a], [Fraction(c) for c in p_deriv(a)]]
    while len(seq[-1]) > 1 or seq[-1][0] != 0:
        rr = p_rem(seq[-2], seq[-1])
        if len(rr) == 1 and rr[0] == 0:
            break
        seq.append([-c for c in rr])
        if len(seq[-1]) == 1:
            break
    return seq

def sign_changes(seq, x):
    s = [p_eval(q, x) for q in seq]
    s = [v for v in s if v != 0]
    return sum(1 for i in range(len(s) - 1) if (s[i] > 0) != (s[i + 1] > 0))

def integer_roots(a, lo, hi):
    """all integer roots of integer polynomial a in [lo, hi], exact.
    Uses square-free part via Sturm on a/gcd(a,a') implicitly: Sturm counts distinct roots."""
    out = []
    if not any(a):
        raise ValueError("zero polynomial")
    seq = sturm(a)
    def rec(l, h):  # roots in (l, h]
        if h - l <= 8:
            for x in range(l + 1, h + 1):
                if p_eval(a, x) == 0:
                    out.append(x)
            return
        if p_eval(a, l) != 0 and p_eval(a, h) != 0:
            # Sturm: number of distinct real roots in (l,h) when a(l), a(h) != 0
            if sign_changes(seq, l) - sign_changes(seq, h) == 0:
                return
        m = (l + h) // 2
        rec(l, m)
        rec(m, h)
    rec(lo - 1, hi)
    return out

# ---------------------------------------------------------------- divisors
def admissible_prime(l, e, role):
    """can prime l divide n1 (role 'n') or d1 (role 'd') of type e?  (Lemma A4)
    e=2: n1=C+ (3 or 1 mod 3), d1=B (2 or 1 mod 4);  e=3: n1=B, d1=C-."""
    kind = ('C' if role == 'n' else 'B') if e == 2 else ('B' if role == 'n' else 'C')
    if kind == 'B':
        return l == 2 or l % 4 == 1
    return l == 3 or l % 3 == 1

def max_exp(l, kind_cap):
    return kind_cap

def divisors_bounded(fac, bound, filt):
    """divisors of prod l^k (fac dict) <= bound, restricted by filt(l) and caps (2,3 exponent<=1)"""
    items = [(l, k) for l, k in fac.items() if filt(l)]
    out = [1]
    for l, k in items:
        if l in (2, 3):
            k = min(k, 1)
        new = []
        for d in out:
            x = d
            for _ in range(k):
                x *= l
                if x > bound:
                    break
                new.append(x)
        out += new
    return out

# ---------------------------------------------------------------- main solver
def solve_pair(U, lower, used, counts, facA, facB, prefer=None, stats=None):
    """All (p,e,q,f) with p<q, primes > lower, not in used, exponent multiset consistent with
    counts=(c2,c3) (c2+c3 == 2).  facA/facB: factorization dicts of A and B (fully certified)."""
    A, B = U
    D = A - B
    c2, c3 = counts
    types = []
    for e in (2, 3):
        for f in (2, 3):
            if (e == 2) + (f == 2) == c2 and (e == 3) + (f == 3) == c3:
                types.append((e, f))
    lo, hi = window(U, lower, None)
    sols = set()
    if lo > hi:
        return sols
    width = hi - lo
    # rough cost model
    method = prefer
    if method is None:
        method = 'window' if width < 200000 else 'divisor'
    if stats is not None:
        stats[method] = stats.get(method, 0) + 1
    if method == 'window':
        x = lo
        while x <= hi:
            if is_prime_certain(x) and x not in used:
                for (e, f) in types:
                    v = r(x, e)
                    if v[0] * B >= v[1] * A:
                        continue
                    res = div(U, v)
                    for (q, ff) in last_prime_reconstruct(res, used | {x}, x, (f,)):
                        sols.add((x, e, q, ff))
            x += 1
        return sols
    # divisor method
    for (e, f) in types:
        n1hi, d1hi = nd(hi, e)
        bound = n1hi * d1hi
        dA = divisors_bounded(facA, bound, lambda l: admissible_prime(l, e, 'n'))
        dB = divisors_bounded(facB, bound, lambda l: admissible_prime(l, e, 'd'))
        for gA in dA:
            for gB in dB:
                G = gA * gB
                if G > bound:
                    continue
                # polynomial in p:  n1(p), d1(p) coefficient lists (ascending)
                if e == 2:
                    n1 = [1, 1, 1]; d1 = [1, 0, 1]
                else:
                    n1 = [1, 0, 1]; d1 = [1, -1, 1]
                h = [D * d1[0], D * d1[1] - B, D * d1[2]]
                h2 = [0] * 5
                for i in range(3):
                    for j in range(3):
                        h2[i + j] += h[i] * h[j]
                F = h2[:]
                F[0] += G * G
                for i in range(3):
                    F[i] -= G * B * n1[i]
                if f == 3:
                    for i in range(3):
                        F[i] -= G * h[i]
                for x in integer_roots(p_trim(F), lo, hi):
                    if x <= lower or x in used or not is_prime_certain(x):
                        continue
                    v = r(x, e)
                    if v[0] * B >= v[1] * A:
                        continue
                    res = div(U, v)
                    for (q, ff) in last_prime_reconstruct(res, used | {x}, x, (f,)):
                        sols.add((x, e, q, ff))
    return sols
