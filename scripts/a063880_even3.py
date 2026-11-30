"""Even cores with three primes, 2^a q^b s^c (3 <= q < s odd primes), for a <= A.

For fixed a, r(q, b) r(s, c) = T_a := 2 / r(2, a) = 1 + 3 / (2^(a+1) - 1).

* q is bounded: r(q, b) r(s, c) < (q/(q-1))^2 since s > q, so (q/(q-1))^2 > T_a.
* For fixed q, b ranges over all b >= 2 and t = T_a / r(q, b) decreases to
  t_inf = T_a (q-1)/q.  If t_inf <= 1, b is bounded by t > 1 and s by the
  window for each t. If t_inf > 1, every admissible s satisfies
  s/(s-1) > t_inf, i.e. s < 1 + 1/(t_inf - 1).  (t_inf = 1 would need
  q = (2^(a+1) + 2)/3, an even number > 2, so it never happens.)
* For each pair (q, s) the exponents are settled exactly by solve() from
  a063880_verify.py (no exponent cap).
"""
import sys
from fractions import Fraction as F

sys.path.insert(0, __import__("os").path.dirname(__file__))
import a063880_verify as V  # noqa: E402

isprime = lambda n: n > 1 and all(n % d for d in range(2, int(n ** 0.5) + 1))


def even3(a):
    T = F(2) / V.r(2, a)
    sols, pairs = [], 0
    q = 3
    while (F(q, q - 1)) ** 2 > T:
        if isprime(q):
            t_inf = T * F(q - 1, q)
            assert t_inf != 1
            if t_inf > 1:
                s_max = 1 + 1 / (t_inf - 1)           # s < s_max
            else:
                # b bounded: need T / r(q, b) > 1; s window from smallest t
                b = 2
                while V.r(q, b) < T:
                    b += 1
                t_min = T / V.r(q, b - 1)
                s_max = 1 + 1 / (t_min - 1)
            s = q + 1
            while s < s_max:
                if isprime(s):
                    pairs += 1
                    V.steps = 0  # per-pair step budget
                    for e in V.solve(T, [q, s], []):
                        sols.append((q, s, e))
                s += 1
        q += 1
    return sols, pairs


if __name__ == "__main__":
    A = int(sys.argv[1])
    for a in range(2, A + 1):
        sols, pairs = even3(a)
        print(f"a={a}: T_a={float(F(2) / V.r(2, a)):.6f}, prime pairs checked={pairs}, "
              f"solutions={sols}")
        sys.stdout.flush()
