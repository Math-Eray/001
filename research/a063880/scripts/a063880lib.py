"""Exact-arithmetic library for A063880 research (session 2026-12-02).

All decisions use Python integers / reduced (num, den) pairs.  No floating point is used
in any proof-relevant decision.

Contents
  sigma_pe, usigma_pe, r(p,e)            local ratio sigma(p^e)/(1+p^e), reduced
  is_prime                                deterministic Miller-Rabin (proven correct < 3.3e24),
                                          returns None ("unknown") above that bound
  last_prime_reconstruct (Lemma A2)       residual A/B -> unique (p,e), e in {2,3}
  euler_decode (Lemma B1)                 U = prod_{s in S} s/(s-1) -> unique S, or NONE / INCONCLUSIVE
  a_l(p,e,l)                              l-adic valuation of r(p,e) (absorption-graph weights, Track C)
"""
from math import gcd, isqrt

# ---------------------------------------------------------------- basic arithmetic
def sigma_pe(p, e):
    return (p ** (e + 1) - 1) // (p - 1)

def usigma_pe(p, e):
    return 1 + p ** e

def red(a, b):
    g = gcd(a, b)
    return a // g, b // g

def r(p, e):
    """reduced (num, den) of sigma(p^e)/(1+p^e)"""
    return red(sigma_pe(p, e), usigma_pe(p, e))

def mul(x, y):
    return red(x[0] * y[0], x[1] * y[1])

def div(x, y):
    return red(x[0] * y[1], x[1] * y[0])

def vp(n, p):
    if n == 0:
        raise ValueError("v_p(0)")
    k = 0
    while n % p == 0:
        n //= p
        k += 1
    return k

# ---------------------------------------------------------------- primality
_MR_BASES = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41)
_MR_LIMIT = 3317044064679887385961981  # deterministic for n < this with the 13 bases above

def is_prime(n):
    """True/False, proven, for n < 3.317e24.  Returns None (unknown) above."""
    if n < 2:
        return False
    for p in _MR_BASES:
        if n % p == 0:
            return n == p
    if n >= _MR_LIMIT:
        return None
    d, s = n - 1, 0
    while d % 2 == 0:
        d //= 2
        s += 1
    for a in _MR_BASES:
        x = pow(a, d, n)
        if x == 1 or x == n - 1:
            continue
        for _ in range(s - 1):
            x = x * x % n
            if x == n - 1:
                break
        else:
            return False
    return True

def is_prime_certain(n):
    """True/False; raises if unknown."""
    t = is_prime(n)
    if t is None:
        raise ArithmeticError("primality unknown for %d" % n)
    return t

# ---------------------------------------------------------------- Lemma A2
def last_prime_reconstruct(res, used=frozenset(), lower=4, exps=(2, 3)):
    """Lemma A2.  res=(A,B) reduced, A/B = r(p,e) with p prime, e in {2,3}.
    Then p = A - B (both local fractions are reduced and num-den = p).
    Returns list of (p,e) (at most one per exponent; in fact at most one overall)."""
    A, B = res
    out = []
    if A <= B:
        return out
    p = A - B
    if p <= lower or p in used:
        return out
    if 2 in exps and B == p * p + 1 and A == p * p + p + 1 and is_prime_certain(p):
        out.append((p, 2))
    if 3 in exps and A == p * p + 1 and B == p * p - p + 1 and is_prime_certain(p):
        out.append((p, 3))
    return out

# ---------------------------------------------------------------- factoring (for B1)
def _pollard_brent(n, budget=300000):
    import random
    if n % 2 == 0:
        return 2
    rng = random.Random(n)
    while True:
        y, c, m = rng.randrange(1, n), rng.randrange(1, n), 128
        g = q = rr = 1
        while g == 1:
            if rr > budget:
                raise ArithmeticError("Pollard-Brent budget exhausted on %d-digit composite" % len(str(n)))
            x = y
            for _ in range(rr):
                y = (y * y + c) % n
            k = 0
            while k < rr and g == 1:
                ys = y
                for _ in range(min(m, rr - k)):
                    y = (y * y + c) % n
                    q = q * abs(x - y) % n
                g = gcd(q, n)
                k += m
            rr *= 2
        if g == n:
            g = 1
            while g == 1:
                ys = (ys * ys + c) % n
                g = gcd(abs(x - ys), n)
        if g != n:
            return g

def factor(n, trial=10 ** 5):
    """Full factorization dict, or raise ArithmeticError if a cofactor's primality is unknown."""
    f = {}
    for p in (2, 3, 5):
        while n % p == 0:
            f[p] = f.get(p, 0) + 1
            n //= p
    p = 7
    while p * p <= n and p < trial:
        while n % p == 0:
            f[p] = f.get(p, 0) + 1
            n //= p
        p += 2
    stack = [n] if n > 1 else []
    while stack:
        m = stack.pop()
        if m == 1:
            continue
        t = is_prime(m)
        if t is None:
            raise ArithmeticError("cannot certify primality of %d-digit cofactor" % len(str(m)))
        if t:
            f[m] = f.get(m, 0) + 1
            continue
        d = _pollard_brent(m)
        stack += [d, m // d]
    return f

# ---------------------------------------------------------------- Lemma B1
def euler_decode(U, min_prime=2, forbidden=frozenset()):
    """Lemma B1.  U=(A,B)>0 reduced.  Decide whether U = prod_{s in S} s/(s-1) for a set S of
    distinct primes, all >= min_prime and not in `forbidden`.
    Returns ('REP', S) | ('NONE', reason) | ('INCONCLUSIVE', reason).
    Uniqueness: max S = P^+(A) and v_q(A)=1 at every step (see VERIFIED_LEMMAS/B1)."""
    A, B = red(*U)
    S = []
    upper = None
    while (A, B) != (1, 1):
        if A < B:
            return ('NONE', 'U<1 at step %d' % len(S))
        if A == 1:
            return ('NONE', 'numerator 1')
        try:
            fa = factor(A)
        except ArithmeticError as ex:
            return ('INCONCLUSIVE', str(ex))
        q = max(fa)
        if q < min_prime or (upper is not None and q >= upper) or q in forbidden:
            return ('NONE', 'largest prime %d violates bounds' % q)
        if fa[q] != 1:
            return ('NONE', 'v_q(A)=%d>1 for q=%d' % (fa[q], q))
        S.append(q)
        A, B = red(A * (q - 1), B * q)
        upper = q
    # independent re-check
    num = den = 1
    for s in S:
        num *= s
        den *= s - 1
    assert red(num, den) == red(*U)
    return ('REP', sorted(S))

# ---------------------------------------------------------------- Track C weights
def a_l(p, e, l):
    """v_l(r(p,e)) = v_l(sigma(p^e)) - v_l(1+p^e)"""
    return vp(sigma_pe(p, e), l) - vp(usigma_pe(p, e), l)

def primes_upto(n):
    s = bytearray([1]) * (n + 1)
    s[0:2] = b'\x00\x00'
    for i in range(2, isqrt(n) + 1):
        if s[i]:
            s[i * i::i] = bytearray(len(s[i * i::i]))
    return [i for i in range(n + 1) if s[i]]
