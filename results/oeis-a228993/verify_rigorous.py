#!/usr/bin/env python3
"""
Rigorous computer-assisted proof of Lemma C (interval arithmetic via mpmath.iv; discrete parts exact via Fraction).

Goal:   For all x in X = (3,4)\\Q, f(f(x)) in C_2°, where C_2 = I(3,3,1) = [13/4, 23/7].
        Also prints rigorous outer enclosures of f(X) and f^2(X).

Mathematical basis (PROOF.md Lemmas 0/A/B):
  * A "piece" P = (prefix p = [a_0..a_k], interval J): consists of points with prefix p whose convergents c_j (j>k) all lie in J.
    Regular cylinder: J = closed cylinder I(p); tail group (a_{k+1} >= M): J = hull([p], [p, M]).
  * For irrational points in P: T_{k+1} = c_{k+1} + 1/T_{k+2} with c_{k+1} in J, so T_{k+1} lies in
    the invariant interval of T |-> [lo + 1/T_max, hi + 1/T_min] for [lo, hi]. Iterating from [lo, hi+1/lo]
    gives a valid outer enclosure at every step. Then f(x) = G(c_0, ..., c_k, T_{k+1}) (monotone in T) is evaluated in interval arithmetic.
  * For rational points in P of depth > k: T_{k+1} in [lo, hi + 1/lo] (since the last level has T_m = c_m with no tail).
    The rational point [p] of exact depth k (when p is canonical) is handled separately via exact f_exact.
  * Proving "r not in f(X)": subdivide X into pieces until every piece's (irrational) enclosure excludes r.

Run: python3 verify_rigorous.py      (exits 0 if all checks pass)
"""
import sys, time
from fractions import Fraction as Fr
from mpmath import iv, mpf

iv.dps = 40
t0 = time.time()

def convergents(a):
    P, Q = [a[0]], [1]; pm, qm = 1, 0
    for t in a[1:]:
        P.append(t * P[-1] + pm); Q.append(t * Q[-1] + qm); pm, qm = P[-2], Q[-2]
    return [Fr(p, q) for p, q in zip(P, Q)]

def cf_value(a):
    v = Fr(a[-1])
    for t in reversed(a[:-1]): v = t + 1 / v
    return v

def ivq(fr):  # Rigorous interval enclosure of a Fraction
    return iv.mpf(fr.numerator) / iv.mpf(fr.denominator)

def hull_frac(x, y):
    return (min(x, y), max(x, y))

def f_exact(r):
    n, d = r.numerator, r.denominator; a = []
    while d: a.append(n // d); n, d = d, n % d
    c = convergents(a); v = c[-1]
    for t in reversed(c[:-1]): v = t + 1 / v
    return v

def tail_box(lo, hi, rational):
    """Interval enclosing T_{k+1}, where lo and hi are Fractions."""
    L, H = ivq(lo), ivq(hi)
    if rational:
        return iv.mpf([L.a, (H + 1 / L).b])
    tmin, tmax = L, H + 1 / L
    for _ in range(40):
        ntmin = L + 1 / tmax; ntmax = H + 1 / tmin
        tmin = iv.mpf([max(tmin.a, ntmin.a), max(tmin.a, ntmin.a)])
        tmax = iv.mpf([min(tmax.b, ntmax.b), min(tmax.b, ntmax.b)])
    return iv.mpf([tmin.a, tmax.b])

def G_box(c, T):
    v = ivq(c[-1]) + 1 / T
    for t in reversed(c[:-1]): v = ivq(t) + 1 / v
    return v

class Piece:
    __slots__ = ("p", "J", "tail")
    def __init__(self, p, J, tail):
        self.p, self.J, self.tail = p, J, tail   # tail: None for a regular cylinder, else M
    def xrange(self):
        """Range of x (closed interval of Fractions)."""
        if self.tail is None:
            q = self.p[:-1] + [self.p[-1] + 1]
            return hull_frac(cf_value(self.p), cf_value(q))
        return self.J
    def enclosure(self, rational=False):
        c = convergents(self.p)
        return G_box(c, tail_box(self.J[0], self.J[1], rational))
    def special(self):
        """Canonical rational point [p] of exact depth k (only for regular cylinder nodes)."""
        if self.tail is not None or len(self.p) < 2 or self.p[-1] < 2: return None
        return cf_value(self.p)
    def children(self, M):
        p = self.p; out = []
        for j in range(1, M):
            q = p + [j]
            out.append(Piece(q, hull_frac(cf_value(q), cf_value(p + [j + 1])), None))
        out.append(Piece(p, hull_frac(cf_value(p), cf_value(p + [M])), M))
        return out

def roots(M):
    # (3,4) = union_{a_1} I(3,a_1); group a_1 >= M into one tail piece: x in (3, 3+1/M]
    return Piece([3], None, None).children(M) if False else \
        [Piece([3, j], hull_frac(cf_value([3, j]), cf_value([3, j + 1])), None) for j in range(1, M)] + \
        [Piece([3], (Fr(3), cf_value([3, M])), M)]

def refine_tail(pc, M):
    """Subdivide tail group (p, a_{k+1} >= M) into cylinders a_{k+1}=M..2M-1 plus new tail a_{k+1} >= 2M."""
    p = pc.p; out = []
    for j in range(pc.tail, 2 * pc.tail):
        q = p + [j]; out.append(Piece(q, hull_frac(cf_value(q), cf_value(p + [j + 1])), None))
    out.append(Piece(p, hull_frac(cf_value(p), cf_value(p + [2 * pc.tail])), 2 * pc.tail))
    return out

def split(pc, M):
    return refine_tail(pc, pc.tail) if pc.tail is not None else pc.children(M)

# ------------------------------------------------------------------ Step 1: Rigorous outer enclosure of f(X)
def cover_image(tol, M=12, maxn=200000):
    stack = roots(M); out = []; n = 0
    while stack:
        pc = stack.pop(); n += 1
        if n > maxn: raise RuntimeError("piece budget exceeded")
        E = pc.enclosure()
        if E.delta < tol: out.append((E.a, E.b))
        else: stack.extend(split(pc, M))
    return out, n

def union(ints):
    ints = sorted(ints, key=lambda t: t[0]); res = []
    for a, b in ints:
        if res and a <= res[-1][1]: res[-1] = (res[-1][0], max(res[-1][1], b))
        else: res.append((a, b))
    return res

def meets(xr, U):
    lo, hi = mpf(xr[0].numerator) / xr[0].denominator, mpf(xr[1].numerator) / xr[1].denominator
    return any(not (hi < a or lo > b) for a, b in U)

def in_U(r, U):
    R = ivq(r)
    return any(not (R.b < a or R.a > b) for a, b in U)

# ------------------------------------------------------------------ Automated proof of r not in f(X)
def exclude(r, M=12, maxn=200000):
    R = ivq(r); stack = roots(M); n = 0
    while stack:
        pc = stack.pop(); n += 1
        if n > maxn: return False, n
        E = pc.enclosure()
        if E.b < R.a or E.a > R.b: continue
        stack.extend(split(pc, M))
    return True, n

# ------------------------------------------------------------------ Step 2: f(U1) subset target (including rationals)
def cover_second(U, target, M=12, maxn=400000):
    tlo, thi = ivq(target[0]), ivq(target[1])
    stack = roots(M); n = 0; specials = []; hull2 = [mpf('inf'), mpf('-inf')]
    while stack:
        pc = stack.pop(); n += 1
        if n > maxn: return False, n, specials, hull2, "budget"
        if not meets(pc.xrange(), U): continue
        s = pc.special()
        if s is not None and in_U(s, U): specials.append(s)
        E = pc.enclosure(rational=True)
        if E.a > tlo.b and E.b < thi.a:
            hull2 = [min(hull2[0], E.a), max(hull2[1], E.b)]; continue
        if len(pc.p) > 12: return False, n, specials, hull2, f"stuck at prefix {pc.p}"
        stack.extend(split(pc, M))
    return True, n, specials, hull2, ""

ok = True
def check(name, cond, info=""):
    global ok
    print(("PASS " if cond else "FAIL ") + name + ("  " + info if info else "")); sys.stdout.flush()
    ok &= bool(cond)

target = (Fr(13, 4), Fr(23, 7))                     # C_2 = I(3,3,1)
pieces1, n1 = cover_image(tol=mpf("2e-4"))
U1 = union(pieces1)
check("Step 1: rigorous outer enclosure of f(X)", True,
      f"{len(U1)} intervals, hull [{iv.nstr(iv.mpf(U1[0][0]), 8)}, {iv.nstr(iv.mpf(U1[-1][1]), 8)}], {n1} pieces")

good, n2, specials, hull2, why = cover_second(U1, target)
check("Step 2: for all y in U1 (including rationals, except specials), f(y) in C_2°", good,
      f"{n2} pieces; f^2 enclosure subset [{iv.nstr(iv.mpf(hull2[0]), 8)}, {iv.nstr(iv.mpf(hull2[1]), 8)}] {why}")

# Special rational points: either f(s) in C_2°, or prove s not in f(X)
bad = []
for s in sorted(set(specials)):
    v = f_exact(s)
    if target[0] < v < target[1]: continue
    ex, ne = exclude(s)
    print(f"     special point {s}: f={float(v):.6f} not in C_2°, exclude s not in f(X): {'proved' if ex else 'failed'} ({ne} pieces)")
    if not ex: bad.append(s)
check(f"Step 3: all {len(set(specials))} special rational points resolved", not bad, "unresolved: " + str(bad))


# ------------------------------------------------------------------ Step 4 (partial Lemma E): small-denominator rationals not in f(X)
# Lemma E-loc: points x in tail group (p, a_{k+1}>=M) satisfy f(x) != f(rho^sigma), rho=[p]. When rho^2+4 is a rational square,
# f(rho^sigma) is rational and naive search subdivides forever along that tail; E-loc rules out that tail directly.
from math import gcd, isqrt
import bisect
def onesided_rational_limit(pc):
    rho = cf_value(pc.p)
    m2 = rho.numerator ** 2 + 4 * rho.denominator ** 2; m = isqrt(m2)
    if m * m != m2: return None
    v = Fr(rho.numerator + m, 2 * rho.denominator)
    c = convergents(pc.p)
    for t in reversed(c[:-1]): v = t + 1 / v
    return v
def exclude_eloc(r, maxn=100000):
    R = ivq(r); stack = roots(12); n = 0; used = 0
    while stack:
        pc = stack.pop(); n += 1
        if n > maxn: return False, n, used
        E = pc.enclosure()
        if E.b < R.a or E.a > R.b: continue
        if pc.tail is not None and len(pc.p) >= 2 and onesided_rational_limit(pc) == r:
            used += 1; continue
        stack.extend(split(pc, 12))
    return True, n, used
A_ = [float(a) for a, b in U1]; B_ = [float(b) for a, b in U1]
def inU_fast(r):
    x = r.numerator / r.denominator; i = bisect.bisect_right(A_, x + 1e-12) - 1
    return i >= 0 and x <= B_[i] + 1e-12          # Used only to filter candidates; rationals outside U1 are excluded by Step 1
QMAX = 200
cands = [Fr(p, q) for q in range(1, QMAX + 1) for p in range(3 * q + 1, 4 * q) if gcd(p, q) == 1 and inU_fast(Fr(p, q))]
# Rigor: f(X) subset U1 (Step 1), so rationals outside U1 are automatically excluded; float filter adds 1e-12 margin on both sides
fails = []; eloc = []
for r in cands:
    good_, n_, u_ = exclude_eloc(r)
    if not good_: fails.append(r)
    if u_: eloc.append(r)
check(f"Step 4: all {len(cands)} rationals with q<={QMAX} in f(X) enclosure are not in f(X)", not fails,
      f"used E-loc: {[str(x) for x in eloc]}; unexcluded: {fails}")
print(f"\n{'LEMMA C PROVED + E(q<=200) PROVED (computer-assisted)' if ok else 'LEMMA C NOT ESTABLISHED'}   ({time.time()-t0:.1f}s)")
sys.exit(0 if ok else 1)
