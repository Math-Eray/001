"""Rigorous exponent search for A063880 cores with a FIXED set of primes.

Given primes q_1 < ... < q_k, decide all exponent tuples (e_i >= 2) with
    prod_i r(q_i, e_i) = t,     r(q, e) = sigma(q^e) / (1 + q^e),
using exact rational arithmetic and no exponent cap.

Facts used (each is elementary and proved in docs/A063880.md):
  (F1) r(q, e) is strictly increasing in e;
  (F2) r(q, e) < q / (q - 1) for all e, and r(q, e) -> q / (q - 1).
So for e >= E the factor r(q, e) lies in [r(q, E), q/(q-1)), and the remaining
target lies in the half-open interval (t (q-1)/q, t / r(q, E)].  If no exponents
of the remaining primes can land in that interval, no e >= E works.

`can(J, L)` answers "do exponents for primes L give a product in J = (x, y]?".
It only answers True after exhibiting exponents, and only answers False through
(F1)/(F2); so both answers are sound.  The search may in principle fail to
terminate (it raises after MAX_STEPS); termination is what certifies the result.
"""
import sys
from fractions import Fraction as F

MAX_STEPS = 10**6
steps = 0


def r(q, e):
    return F(q ** (e + 1) - 1, (q - 1) * (q ** e + 1))


def lim(q):
    return F(q, q - 1)


def tick():
    global steps
    steps += 1
    if steps > MAX_STEPS:
        raise RuntimeError("step limit reached: no certificate")


def can(x, y, L, trace=None):
    """Exist e_q >= 2 (q in L) with x < prod r(q, e_q) <= y ?  Returns witness or None."""
    tick()
    if x >= y:
        return None
    q, rest = L[0], L[1:]
    if not rest:
        if x >= lim(q):
            return None
        e = 2
        while r(q, e) <= x:  # terminates since x < lim(q)
            e += 1
        return [e] if r(q, e) <= y else None
    lo_rest = 1
    hi_rest = 1
    for p in rest:
        lo_rest *= r(p, 2)
        hi_rest *= lim(p)
    e = 2
    while True:
        re = r(q, e)
        # whole remaining range is [lo_rest, hi_rest); need overlap with (x/re, y/re]
        if y / re >= lo_rest and x / re < hi_rest:
            w = can(x / re, y / re, rest)
            if w is not None:
                return [e] + w
        # tail e' >= e + 1: remaining target lies in (x/lim(q), y/r(q, e+1)]
        tx, ty = x / lim(q), y / r(q, e + 1)
        if ty < lo_rest or tx >= hi_rest or can(tx, ty, rest) is None:
            if trace is not None:
                trace.append((q, e))
            return None
        e += 1


def solve(t, L, trace):
    """All exponent tuples with prod r(q, e_q) == t exactly."""
    tick()
    q, rest = L[0], L[1:]
    sols = []
    if not rest:
        if t >= lim(q) or t < r(q, 2):
            return []
        e = 2
        while r(q, e) < t:
            e += 1
        return [[e]] if r(q, e) == t else []
    lo_rest = 1
    hi_rest = 1
    for p in rest:
        lo_rest *= r(p, 2)
        hi_rest *= lim(p)
    e = 2
    while True:
        tt = t / r(q, e)
        if tt < lo_rest:
            trace.append((q, e - 1, "size"))
            break
        if tt < hi_rest:
            for s in solve(tt, rest, trace):
                sols.append([e] + s)
        tx, ty = t / lim(q), t / r(q, e + 1)
        if ty < lo_rest or tx >= hi_rest or can(tx, ty, rest) is None:
            trace.append((q, e, "tail"))
            break
        e += 1
    return sols


if __name__ == "__main__":
    primes = [int(a) for a in sys.argv[1:]]
    trace = []
    sols = solve(F(2), primes, trace)
    print(f"primes {primes}: solutions {sols}; steps {steps}")
    print("  exponent cut-offs (prime, last exponent tried, reason):", trace[:12],
          "..." if len(trace) > 12 else "")
