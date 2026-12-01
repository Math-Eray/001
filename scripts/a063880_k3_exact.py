#!/usr/bin/env python3
r"""Exact rational certification of the k = 3 odd-prime even-core polytope (592 -> 21 patterns).

Uses 100% exact rational arithmetic (fractions.Fraction 2D Sutherland-Hodgman half-plane clipping):
  - ZERO floating-point operations anywhere in the exclusion proof.
  - Incorporates unconditional |F| = 1 non-vanishing (MathProof/A063880InfF1.lean),
    so every partition (F, S, L) of the 3 odd primes has Q_{F,S,L} != 0 unconditionally.
  - Incorporates exact reduced divisibility B_i | N * prod_{j!=i} A_j (since gcd(A_i, B_i) = 1
    identically via the Bezout identity).
  - Incorporates two unconditional mod-q_i algebraic theorems (Phase 1 upgrade):
      1. Cross-divisibility theorem: for every permutation (i1, i2, i3),
           q_{i2} | (K_{i3} * c_{i3} - Q_{{i1},{i3},{i2}}) != 0,
         where K_{i3} = N * A_{i1} * A_{i2} / B_{i3} >= 1 and c_{i3} = q_{i3} B_{i3} - (q_{i3}-1) A_{i3}.
      2. Mod-q_i defect congruence theorem:
           q_i | (Q_{F,S,L} - Q_{F\{i},S,L+{i}}) != 0
         unconditionally when (a) L = empty, F != empty, S != empty (LHS > 1 > RHS),
         (b) |F|=|S|=|L|=1 with e_i == 3 (mod 4) (parity), or
         (c) |F|=|S|=|L|=1 with even e_i >= 4 (q_i^{e_i-1} | N contradicts q_i >= N/3).
  - Sharp explicit constant for a >= 13 (N >= 16383, q_i >= 5461):
      C_3^sharp = 7 (since c_Q < 3.01, c_K < 1.01, c_cross < 4.01, c_modq < 6.01 < 7),
      log(7) < 1.946 =>
        * eps < 1/100 for all a >= 280 (N >= e^195) -> at most 21 patterns (6 balanced)
        * eps < 1/20  for all a >= 56               -> at most 27 patterns
        * eps < 1/10  for all a >= 28               -> at most 34 patterns

Result (592 admissible patterns with 2 <= e_1 <= e_2 <= e_3 <= 30):
  - 571 patterns are rigorously EXCLUDED for all a >= 280 (eps = 1/100).
  - Exactly 21 patterns survive (6 more eliminated vs. previous 27:
      (2,2,15), (2,6,15), (2,7,13), (2,7,17), (2,8,15), (2,11,11)).
  - Exactly 6 patterns survive at the balanced point x = (1, 1, 1):
      (2, 3, 3), (2, 5, 7), (3, 3, 4), (3, 5, 5), (4, 5, 7), (4, 7, 9).
"""
from fractions import Fraction
import itertools
import sys
import time


def v2(n: int) -> int:
    c = 0
    while n % 2 == 0:
        n //= 2
        c += 1
    return c


def admissible(es) -> bool:
    return sum(v2(e + 1) - 1 for e in es if e % 2 == 1) == 1 + sum(1 for e in es if e % 2 == 0)


def deg(e: int) -> int:
    """Degree of reduced cyclotomic numerator A_i and denominator B_i."""
    return e - 1 if e % 2 == 1 else e


def q_terms(es, F, S, L):
    """Linear exponent terms t (representing 1 + t . x >= 0) for cluster defect Q_{F,S,L}."""
    base = [0, 0, 0]
    for i in F:
        base[i] += deg(es[i])
    for i in S:
        base[i] += 1
    terms = []
    for i in S:
        t = base[:]
        t[i] -= es[i]
        terms.append(tuple(t))
    for i in L:
        t = base[:]
        t[i] -= 1
        terms.append(tuple(t))
    return terms


def constraints(es, use_modq: bool = True):
    """Exact linear disjunctions (1 + t . x >= 0) for k = 3 odd primes."""
    out = set()
    # 1. All cluster defects Q_{F,S,L}: nonzero unconditionally for k = 3
    #    (T1 parity if F=empty, T2/T3 sign if S or L empty, no_inf_F1_target_even if |F|=1).
    for assign in itertools.product("FSL", repeat=3):
        F = [i for i in range(3) if assign[i] == "F"]
        S = [i for i in range(3) if assign[i] == "S"]
        L = [i for i in range(3) if assign[i] == "L"]
        if not (S or L) or not (F or S):
            continue
        out.add(tuple(sorted(set(q_terms(es, F, S, L)))))

    # 2. Exact divisibility B_i | N * prod_{j != i} A_j (since gcd(A_i, B_i) = 1).
    for i in range(3):
        t = tuple(deg(es[j]) if j != i else -deg(es[i]) for j in range(3))
        out.add((t,))

    if use_modq:
        # 3. Cross-divisibility theorem: q_{i2} | (K_{i3} c_{i3} - Q_{{i1},{i3},{i2}}) != 0.
        for i1, i2, i3 in itertools.permutations(range(3)):
            d1, d2 = deg(es[i1]), deg(es[i2])
            e3 = es[i3]
            t1 = [0, 0, 0]
            t1[i1], t1[i2], t1[i3] = d1, d2 - 1, -(e3 - 1)
            t2 = [0, 0, 0]
            t2[i1], t2[i2], t2[i3] = d1, -1, 1 - e3
            t3 = [0, 0, 0]
            t3[i1], t3[i2], t3[i3] = d1, -2, 1
            out.add(tuple(sorted({tuple(t1), tuple(t2), tuple(t3)})))

        # 4a. Unconditional mod-q_i defect congruence for L = empty, F != empty, S != empty.
        for assign in itertools.product("FS", repeat=3):
            F = [i for i in range(3) if assign[i] == "F"]
            S = [i for i in range(3) if assign[i] == "S"]
            if not F or not S:
                continue
            for i in F:
                F2 = [j for j in F if j != i]
                ts = q_terms(es, F, S, []) + q_terms(es, F2, S, [i])
                shifted = [tuple(t[j] - (1 if j == i else 0) for j in range(3)) for t in ts]
                out.add(tuple(sorted(set(shifted))))

        # 4b. Unconditional mod-q_i defect congruence for |F|=|S|=|L|=1 when
        #     e_i == 3 (mod 4) (parity) or e_i is even >= 4 (q_i^{e_i-1} | N impossible).
        for i, s, l in itertools.permutations(range(3)):
            if es[i] % 4 == 3 or (es[i] % 2 == 0 and es[i] >= 4):
                ts = q_terms(es, [i], [s], [l]) + q_terms(es, [], [s], [i, l])
                shifted = [tuple(t[j] - (1 if j == i else 0) for j in range(3)) for t in ts]
                out.add(tuple(sorted(set(shifted))))

    # Drop clauses trivially implied by x_i >= 1 (some term has all coeffs >= 0).
    out = [c for c in out if not any(min(t) >= 0 for t in c)]
    return sorted(out, key=len)


def clip_poly_exact(poly, a: Fraction, b: Fraction, c: Fraction):
    """Exact Sutherland-Hodgman clipping of convex 2D polygon by a*u + b*v + c >= 0."""
    if not poly:
        return []
    res = []
    n = len(poly)
    for i in range(n):
        p1, p2 = poly[i], poly[(i + 1) % n]
        v1 = a * p1[0] + b * p1[1] + c
        v2 = a * p2[0] + b * p2[1] + c
        if v1 >= 0:
            res.append(p1)
            if v2 < 0:
                t = v1 / (v1 - v2)
                res.append((p1[0] + t * (p2[0] - p1[0]), p1[1] + t * (p2[1] - p1[1])))
        elif v2 >= 0:
            t = v1 / (v1 - v2)
            res.append((p1[0] + t * (p2[0] - p1[0]), p1[1] + t * (p2[1] - p1[1])))
    clean = []
    for p in res:
        if not clean or p != clean[-1]:
            clean.append(p)
    if len(clean) > 1 and clean[0] == clean[-1]:
        clean.pop()
    return clean


def feasible_exact(es, i0: int, eps: Fraction, xmax: int = 13, use_modq: bool = True):
    """Exact feasibility test with x_{i0} in [1-eps, 1+eps], other x in [1-eps, xmax+eps],
    and every disjunction satisfied with slack +eps.

    Returns an exact Fraction witness triple x = (x0, x1, x2) if feasible, or None if
    provably infeasible (empty union of exact convex polygons).
    """
    cons = constraints(es, use_modq=use_modq)
    other = [i for i in range(3) if i != i0]
    u_idx, v_idx = other[0], other[1]
    lo = Fraction(1) - eps
    hi = Fraction(xmax) + eps

    cons2d = []
    for cl in cons:
        c2 = []
        always_ok = False
        for t in cl:
            a, b = Fraction(t[u_idx]), Fraction(t[v_idx])
            # Relax t[i0] * x_{i0} over x_{i0} in [1 - eps, 1 + eps] plus +eps slack:
            c = Fraction(1 + t[i0]) + eps * (1 + abs(t[i0]))
            min_v = (a * lo if a >= 0 else a * hi) + (b * lo if b >= 0 else b * hi) + c
            max_v = (a * hi if a >= 0 else a * lo) + (b * hi if b >= 0 else b * lo) + c
            if min_v >= 0:
                always_ok = True
                break
            if max_v >= 0:
                c2.append((a, b, c))
        if always_ok:
            continue
        if not c2:
            return None
        cons2d.append(c2)
    cons2d.sort(key=len)

    box = [(lo, lo), (hi, lo), (hi, hi), (lo, hi)]

    def dfs(poly):
        if not poly:
            return None
        pt = poly[0]
        viol = None
        for c2 in cons2d:
            if not any(a * pt[0] + b * pt[1] + c >= 0 for a, b, c in c2):
                viol = c2
                break
        if viol is None:
            return pt
        for a, b, c in viol:
            np = clip_poly_exact(poly, a, b, c)
            if np:
                res = dfs(np)
                if res is not None:
                    return res
        return None

    pt = dfs(box)
    if pt is None:
        return None
    x = [Fraction(1), Fraction(1), Fraction(1)]
    x[u_idx], x[v_idx] = pt[0], pt[1]
    return x


def balanced_ok(es, use_modq: bool = True) -> bool:
    cons = constraints(es, use_modq=use_modq)
    return all(any(1 + sum(t) >= 0 for t in cl) for cl in cons)


def fmt_frac(q: Fraction) -> str:
    return f"{q.numerator}/{q.denominator}" if q.denominator != 1 else str(q.numerator)


def main():
    emax = int(sys.argv[1]) if len(sys.argv) >= 2 else 30
    eps = Fraction(sys.argv[2]) if len(sys.argv) >= 3 else Fraction(1, 100)
    t0 = time.time()

    pats = [
        es for es in itertools.product(range(2, emax + 1), repeat=3)
        if es[0] <= es[1] <= es[2] and admissible(es)
    ]

    surv0, surv_eps, bal = [], [], []
    for es in pats:
        if balanced_ok(es):
            bal.append(es)
        for i0 in range(3):
            w0 = feasible_exact(es, i0, Fraction(0))
            if w0 is not None:
                surv0.append((es, i0, [fmt_frac(v) for v in w0]))
                break
        for i0 in range(3):
            we = feasible_exact(es, i0, eps)
            if we is not None:
                surv_eps.append(es)
                break

    dt = time.time() - t0
    print(f"Exact rational k=3 certification (EMAX={emax}, XMAX=13, eps={eps}, with mod-q_i theorems) in {dt:.2f}s:")
    print(f"  Admissible patterns : {len(pats)}")
    print(f"  Survivors (eps=0)   : {len(surv0)}")
    print(f"  Survivors (eps={eps}): {len(surv_eps)}")
    print(f"  Balanced at (1,1,1) : {len(bal)} -> {bal}")
    assert len(surv0) == len(surv_eps), "Margin eps too large!"
    print(f"\nSurviving {len(surv0)} patterns (with exact rational witnesses at eps=0):")
    for es, i0, w in surv0:
        tag = " [BALANCED]" if es in bal else ""
        print(f"  {es} (min idx={i0}): x = {w}{tag}")


if __name__ == "__main__":
    main()
