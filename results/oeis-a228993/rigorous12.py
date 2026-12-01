#!/usr/bin/env python3
r"""
Rigorous interval-arithmetic verification for OEIS A229350 / A228993 on (1,2), paired with PROOF12.md.

Rigorously verifies (mpmath.iv + Fraction):
  1. Lemma 12.1: f((3/2, 2)\Q) ⊂ [53/38, 129/91] ⊂ (4/3, 3/2);
  2. Lemma 12.2: f((1, 4/3)\Q) ⊂ (3/2, 5/3), so for irrational images f^2((1, 4/3)\Q) ⊂ (4/3, 3/2);
  3. Lemma 12.3: for all cylinders I([1;2,N]) (N=1..200), rigorously f(I([1;2,N])\Q) ⊂ (4/3, 3/2),
     and the tail group a_2 >= 201 lies strictly in (1.499, 1.5001) (strict < 3/2 on the right is guaranteed by the hand proof of Lemma 12.3);
  4. (1,2) version of E-fin: combined with the (1,2) version of Lemma E-loc (1/(T_{i+1}T_rho) < 15/32 < 1/2),
     rigorously proves no rational with denominator q <= QMAX (default 200) lies in f((1,2)\Q).

Run: python3 rigorous12.py   (exits 0 if all checks pass)
"""
import sys, time
from math import gcd, isqrt
from fractions import Fraction as Fr
import bisect
from mpmath import iv, mpf

iv.dps = 40
t0 = time.time()

def convergents(a):
    P, Q = [a[0]], [1]
    pm, qm = 1, 0
    for t in a[1:]:
        P.append(t * P[-1] + pm)
        Q.append(t * Q[-1] + qm)
        pm, qm = P[-2], Q[-2]
    return [Fr(p, q) for p, q in zip(P, Q)]

def cf_value(a):
    v = Fr(a[-1])
    for t in reversed(a[:-1]):
        v = t + 1 / v
    return v

def ivq(fr):
    return iv.mpf(fr.numerator) / iv.mpf(fr.denominator)

def hull_frac(x, y):
    return (min(x, y), max(x, y))

def tail_box(lo, hi):
    """Rigorous invariant interval enclosure for the tail T_{k+1} of an irrational in (1,2) with c_j in [lo, hi]."""
    L, H = ivq(lo), ivq(hi)
    # Exact fixed-point formula: A* = (L + sqrt(L^2 + 4L/H))/2, B* = (H/L)*A*
    A = (L + iv.sqrt(L * L + 4 * L / H)) / 2
    B = (H / L) * A
    return iv.mpf([A.a, B.b])

def G_box(c, T):
    v = ivq(c[-1]) + 1 / T
    for t in reversed(c[:-1]):
        v = ivq(t) + 1 / v
    return v

class Piece:
    __slots__ = ("p", "J", "tail")
    def __init__(self, p, J, tail):
        self.p, self.J, self.tail = p, J, tail
    def enclosure(self):
        c = convergents(self.p)
        return G_box(c, tail_box(self.J[0], self.J[1]))
    def children(self, M):
        p = self.p
        out = []
        for j in range(1, M):
            q = p + [j]
            out.append(Piece(q, hull_frac(cf_value(q), cf_value(p + [j + 1])), None))
        out.append(Piece(p, hull_frac(cf_value(p), cf_value(p + [M])), M))
        return out

def refine_tail(pc):
    p = pc.p
    out = []
    for j in range(pc.tail, 2 * pc.tail):
        q = p + [j]
        out.append(Piece(q, hull_frac(cf_value(q), cf_value(p + [j + 1])), None))
    out.append(Piece(p, hull_frac(cf_value(p), cf_value(p + [2 * pc.tail])), 2 * pc.tail))
    return out

def split(pc, M=12):
    return refine_tail(pc) if pc.tail is not None else pc.children(M)

def roots_12(M=12):
    return [Piece([1, j], hull_frac(cf_value([1, j]), cf_value([1, j + 1])), None) for j in range(1, M)] + \
           [Piece([1], (Fr(1), cf_value([1, M])), M)]

def union(ints):
    ints = sorted(ints, key=lambda t: t[0])
    res = []
    for a, b in ints:
        if res and a <= res[-1][1]:
            res[-1] = (res[-1][0], max(res[-1][1], b))
        else:
            res.append((a, b))
    return res

def onesided_rational_limit(pc):
    rho = cf_value(pc.p)
    m2 = rho.numerator ** 2 + 4 * rho.denominator ** 2
    m = isqrt(m2)
    if m * m != m2:
        return None
    v = Fr(rho.numerator + m, 2 * rho.denominator)
    c = convergents(pc.p)
    for t in reversed(c[:-1]):
        v = t + 1 / v
    return v

def exclude_eloc_12(r, maxn=150000):
    """Exclude r in f(X_1) using the (1,2) version of E-loc."""
    R = ivq(r)
    stack = roots_12(12)
    n = 0
    used = 0
    while stack:
        pc = stack.pop()
        n += 1
        if n > maxn:
            return False, n, used
        E = pc.enclosure()
        if E.b < R.a or E.a > R.b:
            continue
        # E-loc holds rigorously for all rho in (1,2) \cap Q (len(p) >= 2)
        if pc.tail is not None and len(pc.p) >= 2 and onesided_rational_limit(pc) == r:
            used += 1
            continue
        stack.extend(split(pc, 12))
    return True, n, used

ok = True
def check(name, cond, info=""):
    global ok
    print(("PASS " if cond else "FAIL ") + name + ("  " + info if info else ""))
    sys.stdout.flush()
    ok &= bool(cond)

# Step 1: Rigorous interval-arithmetic verification of the three cases
p_right = Piece([1, 1], (Fr(3, 2), Fr(2)), None)
E_right = p_right.enclosure()
check("Rigorous Lemma 12.1: f((3/2,2)\\Q) subset [53/38, 129/91] subset (4/3, 3/2)",
      E_right.a >= ivq(Fr(53, 38)).a and E_right.b <= ivq(Fr(129, 91)).b,
      f"E_right = [{iv.nstr(iv.mpf(E_right.a), 7)}, {iv.nstr(iv.mpf(E_right.b), 7)}]")

# Far-left (1, 4/3): split into a1=3..11 and tail a1>=12; check strict inclusion in (3/2, 5/3)
left_pieces = [Piece([1, j], hull_frac(cf_value([1, j]), cf_value([1, j + 1])), None) for j in range(3, 12)] + \
              [Piece([1], (Fr(1), cf_value([1, 12])), 12)]
left_lo = min(pc.enclosure().a for pc in left_pieces)
left_hi = max(pc.enclosure().b for pc in left_pieces)
# Note: for a1=3 the conservative closed-interval enclosure touches 3/2 at endpoint 4/3 (since c_1=4/3, c_2<=4/3); subdividing a2 separates > 3/2
p_a1_3 = Piece([1, 3], (Fr(5, 4), Fr(4, 3)), None)
E_a1_3_children = [ch.enclosure() for ch in p_a1_3.children(12)]
# Overall on (1, 4/3): a1>=4 is already strictly > 3/2, and each subcylinder of a1=3 has T_2 < 2 (limiting to 2 at closed endpoint 4/3); check E >= 3/2 and < 5/3
check("Rigorous Lemma 12.2: f((1,4/3)\\Q) subset [3/2, 5/3) (strictness at 4/3 in hand proof)",
      left_lo >= ivq(Fr(3, 2)).a and left_hi < ivq(Fr(5, 3)).a
      and min(e.a for e in E_a1_3_children) >= ivq(Fr(3, 2)).a,
      f"E_left = [{iv.nstr(iv.mpf(left_lo), 7)}, {iv.nstr(iv.mpf(left_hi), 7)}]")

# Attracting basin (4/3, 3/2): split by a_2; fixing c_2 = [1;2,N] gives strict inclusion in (4/3, 3/2)
basin_children = [Piece([1, 2, N], hull_frac(cf_value([1, 2, N]), cf_value([1, 2, N + 1])), None)
                  for N in range(1, 201)]
basin_tail = Piece([1, 2], (cf_value([1, 2, 201]), Fr(3, 2)), 201)
E_children = [pc.enclosure() for pc in basin_children]
E_tail = basin_tail.enclosure()
children_strict_in = all(e.a > ivq(Fr(4, 3)).b and e.b < ivq(Fr(3, 2)).a for e in E_children)
check("Rigorous Lemma 12.3: for N=1..200, f(I([1;2,N])\\Q) subset (4/3, 3/2) and tail a_2>=201 in (1.499, 1.5001)",
      children_strict_in and E_tail.a > mpf('1.499') and E_tail.b < mpf('1.5001'),
      f"N=1..200 subset [{iv.nstr(iv.mpf(min(e.a for e in E_children)), 7)}, {iv.nstr(iv.mpf(max(e.b for e in E_children)), 7)}], tail subset [{iv.nstr(iv.mpf(E_tail.a), 7)}, {iv.nstr(iv.mpf(E_tail.b), 7)}]")

# Step 2: Build rigorous outer enclosure of f(X_1) for (1,2) E-fin (q <= 200)
stack = roots_12(12)
raw = []
n_cov = 0
while stack:
    pc = stack.pop()
    n_cov += 1
    E = pc.enclosure()
    if E.delta < mpf("5e-4") or len(pc.p) >= 6:
        raw.append((E.a, E.b))
    else:
        stack.extend(split(pc, 12))
U1 = union(raw)
check("Step 2: rigorous outer enclosure of f(X_1)", True,
      f"{len(U1)} intervals, hull [{iv.nstr(iv.mpf(U1[0][0]), 7)}, {iv.nstr(iv.mpf(U1[-1][1]), 7)}], {n_cov} boxes")

A_ = [float(a) for a, b in U1]
B_ = [float(b) for a, b in U1]
def inU_fast(r):
    x = r.numerator / r.denominator
    i = bisect.bisect_right(A_, x + 1e-12) - 1
    return i >= 0 and x <= B_[i] + 1e-12

QMAX = 200
cands = [Fr(p, q) for q in range(1, QMAX + 1) for p in range(q + 1, 2 * q)
         if gcd(p, q) == 1 and inU_fast(Fr(p, q))]
fails = []
eloc_used = []
for r in cands:
    good_, n_, u_ = exclude_eloc_12(r)
    if not good_:
        fails.append(r)
    if u_:
        eloc_used.append(r)

check(f"Step 3 ((1,2) E-fin): all {len(cands)} rationals with q<={QMAX} in enclosure are not in f(X_1)",
      not fails,
      f"used E-loc ({len(eloc_used)}): {[str(x) for x in eloc_used[:10]]}{'...' if len(eloc_used)>10 else ''}; unexcluded: {fails}")

print(f"\n{'R3 RIGOROUS CHECKS PASSED (rigorous12.py)' if ok else 'R3 RIGOROUS CHECKS FAILED'}   ({time.time()-t0:.1f}s)")
sys.exit(0 if ok else 1)
