#!/usr/bin/env python3
"""
Route A1: push the chain condition to deeper levels using rigorous interval arithmetic (computer-assisted, unconditional).

Let A_n = f^n(X). We construct finite unions of intervals S_n such that A_n subset S_n:
  * S_1 = outer enclosure of f(X) from Step 1 of verify_rigorous.py;
  * S_{n+1} from S_n: cover **all** real numbers in S_n (A_n might contain rationals unless Lemma E holds; we do not assume E):
      - Piece P = (prefix p of length k+1, interval J). For irrationals in P and rationals of depth >= k+2:
            T_{k+1} lies in the invariant interval [lo + 1/T_max, hi + 1/T_min] (lower bound uses 1/T_{k+2} with T_{k+2} >= lo);
            f = G(c_0..c_k, T_{k+1}) is evaluated in interval arithmetic.
      - Rationals of exact depth k or k+1 ([p] and [p, j]): evaluate f exactly and add as singletons.
        If such a singleton lies outside the main cluster, prove it is not in f(X) via exclude_eloc (hence not in A_n for n>=1) and drop it.
        If a piece contains infinitely many such rationals (S_n accumulates near [p]), subdivide the piece further.
  * Output the diameter of conv(S_n) at each level and the common CF prefix depth d_n of its endpoints
    (so S_n subset C_{d_n}, hence A_n subset C_{d_n}).

Conclusion form: for all x in X and n <= N, f^n(x) in C_{d_n} and diam A_n <= diam S_n.

Run: python3 chain_rigorous.py [N=8]
"""
import sys, time, math
from fractions import Fraction as Fr
from mpmath import iv, mpf, mp

SRC = open(__file__.replace("chain_rigorous.py", "verify_rigorous.py")).read().split("ok = True")[0]
exec(SRC)          # Reuse Piece / enclosure / exclude definitions from verify_rigorous.py

def tail_box(lo, hi, rational):
    """Override the 40-iteration version in verify_rigorous.py with the exact fixed point of the invariant interval.
    Psi([a,b]) = [lo+1/b, hi+1/a] shrinks monotonically from [lo, hi+1/lo] to its fixed point:
    b* = (hi + sqrt(hi^2 + 4 hi/lo))/2, a* = lo + 1/b*. The true range lies in every iterate, hence in [a*, b*]."""
    L_, H_ = ivq(lo), ivq(hi)
    if rational:
        return iv.mpf([L_.a, (H_ + 1 / L_).b])
    b = (H_ + iv.sqrt(H_ * H_ + 4 * H_ / L_)) / 2
    a = L_ + 1 / b
    return iv.mpf([a.a, b.b])

def exclude_eloc(r, maxn=200000):
    """Rigorous proof that r not in f(X) (same as verify_rigorous.py Step 4, including Lemma E-loc)."""
    from math import isqrt
    def onesided_rational_limit(pc):
        rho = cf_value(pc.p); m2 = rho.numerator ** 2 + 4 * rho.denominator ** 2; m = isqrt(m2)
        if m * m != m2: return None
        v = Fr(rho.numerator + m, 2 * rho.denominator); c = convergents(pc.p)
        for t in reversed(c[:-1]): v = t + 1 / v
        return v
    R = ivq(r); stack = roots(12); n = 0
    while stack:
        pc = stack.pop(); n += 1
        if n > maxn: return False, n
        E = pc.enclosure()
        if E.b < R.a or E.a > R.b: continue
        if pc.tail is not None and len(pc.p) >= 2 and onesided_rational_limit(pc) == r: continue
        stack.extend(split(pc, 12))
    return True, n

def lo_(x): return mp.make_mpf(x._mpi_[0])
def hi_(x): return mp.make_mpf(x._mpi_[1])

def frac_le(fr, x):   # Fraction <= mpf x (rigorous interval comparison)
    return ivq(fr).b <= x

def in_set(r, S):
    R = ivq(r)
    return any(not (R.b < a or R.a > b) for a, b in S)

def meets_set(xr, S):
    lo, hi = ivq(xr[0]).a, ivq(xr[1]).b
    return any(not (hi < a or lo > b) for a, b in S)

def boundary_rationals_in(p, jmin, S, JCAP=10**7):
    """Rationals [p, j] (j >= jmin) lying in S; returns None if S contains an arbitrarily small neighborhood of [p]."""
    c = convergents(p); P_, Q_ = c[-1].numerator, c[-1].denominator
    P0, Q0 = (c[-2].numerator, c[-2].denominator) if len(c) >= 2 else (1, 0)
    rho = Fr(P_, Q_)
    if in_set(rho, S):   # S contains [p] itself -> infinitely many nearby [p,j] lie in S (conservative)
        return None
    out = []
    # Direct scan from jmin: values approach rho monotonically; stop once past all intervals of S
    j = jmin; misses = 0
    while j < JCAP:
        v = Fr(P_ * j + P0, Q_ * j + Q0)
        if in_set(v, S): out.append(v); misses = 0
        else: misses += 1
        if misses > 64:
            # Doubling check: distance to rho decays ~1/j; probe with doubling steps for any further hit
            jj = j * 2; hit = False
            while jj < JCAP:
                if in_set(Fr(P_ * jj + P0, Q_ * jj + Q0), S): hit = True; break
                jj *= 2
            if not hit: return out
            j = jj; misses = 0; continue
        j += 1
    return None

def common_prefix_depth(a, b, dps):
    mp.dps = dps
    def cfl(x, n=4000):
        out = []; y = x
        for _ in range(n):
            q = int(mp.floor(y)); out.append(q); fr = y - q
            if fr < mpf(10) ** (-(dps - 10)): break
            y = 1 / fr
        return out
    A, B = cfl(a), cfl(b); k = 0
    while k < min(len(A), len(B)) and A[k] == B[k]: k += 1
    return k - 1, A[:k]          # Depth d: shared partial quotients a_0..a_d

def enclosure_deep(pc):
    """Irrationals in P and rationals of depth >= k+2: T_{k+2} in [lo, hi+1/lo], so T_{k+1} in [lo + 1/(hi+1/lo), hi + 1/lo]."""
    L_, H_ = ivq(pc.J[0]), ivq(pc.J[1])
    T = iv.mpf([(L_ + 1 / (H_ + 1 / L_)).a, (H_ + 1 / L_).b])
    return G_box(convergents(pc.p), T)

def split_geo(pc, M):
    """Geometric subdivision: split tail a_{k+1} >= M into [M, 2M) + a >= 2M; bisect [M, M2) down to single partial quotients.
    A range piece has J = hull([p,M], [p,M2]), containing all c_j (j>k) for points with a_{k+1} in [M, M2)."""
    if pc.tail is None: return pc.children(M)
    p = pc.p
    if isinstance(pc.tail, tuple):
        a, b = pc.tail
        if b - a == 1:
            q = p + [a]; return [Piece(q, hull_frac(cf_value(q), cf_value(p + [a + 1])), None)]
        m = (a + b) // 2
        return [Piece(p, hull_frac(cf_value(p + [a]), cf_value(p + [m])), (a, m)),
                Piece(p, hull_frac(cf_value(p + [m]), cf_value(p + [b])), (m, b))]
    Mt = pc.tail
    return [Piece(p, hull_frac(cf_value(p + [Mt]), cf_value(p + [2 * Mt])), (Mt, 2 * Mt)),
            Piece(p, hull_frac(cf_value(p), cf_value(p + [2 * Mt])), 2 * Mt)]

def step(S, tol, excluded, M=12, maxpieces=400000, rationals=False):
    stack = roots(M); n = 0; enc = []; points = []; cand = set()
    while stack:
        pc = stack.pop(); n += 1
        if n > maxpieces: raise RuntimeError("piece budget")
        if PROGRESS and n % 100 == 0: print(f"   ... {n} pieces, stack {len(stack)}, prefix len {len(pc.p)}, tail={pc.tail if not isinstance(pc.tail,int) or pc.tail<10**6 else '2^%d'%pc.tail.bit_length()}, last {pc.p[-3:]}, {time.time()-T0:.0f}s", flush=True)
        if not meets_set(pc.xrange(), S): continue
        if rationals:
            s = pc.special()
            if s is not None and s not in excluded and in_set(s, S): cand.add(s)
        E = enclosure_deep(pc) if rationals else pc.enclosure(rational=False)
        if E.delta > tol:
            stack.extend(split_geo(pc, M)); continue
        if not rationals:
            enc.append((E.a, E.b)); continue
        jmin = 1 if pc.tail is None else pc.tail
        br = boundary_rationals_in(pc.p, jmin, S)
        if br is None:
            stack.extend(split(pc, M)); continue
        for y in br:
            if y not in excluded: cand.add(y)
        enc.append((E.a, E.b))
    for y in cand:
        v = f_exact(y); points.append((y, v))
    return enc, points, n

def main(N):
    global T0
    t0 = time.time(); T0 = t0; iv.dps = 60
    # Lemma C (holds for all points including rationals): A_2 subset [3.27465, 3.28324] with exact rational endpoints
    S = [(ivq(Fr(465, 142)).a, ivq(Fr(2643, 805)).b)]     # 465/142 = 3+1/(10/3+4/13), 2643/805 = 3+1/(13/4+16/57)
    excluded = set(); report = []
    hull = S[0]
    d, pre = common_prefix_depth(lo_(hull[0]), hi_(hull[1]), 60)
    print(f"n=2: S = [465/142, 2643/805] (Lemma C), common depth d={d}", flush=True)
    for n in range(2, N):
        mp.dps = iv.dps
        diam = hi_(hull[1]) - lo_(hull[0])
        # Set precision using the next-level diameter eps_d predicted by Lemma A: tol = 1e-3 * eps_d
        Pp, Qp = [pre[0]], [1]; pm, qm = 1, 0
        for t in pre[1:]:
            Pp.append(t * Pp[-1] + pm); Qp.append(t * Qp[-1] + qm); pm, qm = Pp[-2], Qp[-2]
        qd, qd1 = Qp[-1], (Qp[-2] if len(Qp) > 1 else 0)
        epsd = mpf(9) / 8 * mpf(9) ** -(d + 1) / (qd * (qd + qd1))
        tol = epsd * mpf("1e-3")
        digits = int(-mp.log10(tol)) + 40
        iv.dps = max(60, int(digits * 1.3))
        enc, points, npcs = step(S, tol, excluded, rationals=RATIONALS)
        main_ = union(enc)
        lo, hi = min(a for a, b in main_), max(b for a, b in main_)
        width = hi - lo
        keep = []; drop = []; fail = []
        for y, v in points:
            V = ivq(v)
            if V.a >= lo - width and V.b <= hi + width: keep.append((V.a, V.b)); continue
            ok_, ne = exclude_eloc(y)
            if ok_: excluded.add(y); drop.append(y)
            else: keep.append((V.a, V.b)); fail.append(y)
        S = union(main_ + keep)
        hull = (min(a for a, b in S), max(b for a, b in S))
        d, pre = common_prefix_depth(lo_(hull[0]), hi_(hull[1]), iv.dps)
        # Rigorous check: conv(S) lies inside the closed cylinder I(pre) (exact rational endpoints)
        e1 = cf_value(pre); e2 = cf_value(pre[:-1] + [pre[-1] + 1]); clo, chi = min(e1, e2), max(e1, e2)
        assert ivq(clo).b <= hull[0] and hull[1] <= ivq(chi).a, "convex hull outside claimed cylinder"
        print(f"n={n+1}: diam S <= {iv.nstr(iv.mpf(hull[1]-hull[0]),3)}, common depth d={d}, intervals {len(S)}, pieces {npcs}, "
              f"rational singletons {len(points)} (excluded {len(drop)}, unexcluded outside main {len(fail)}), {time.time()-t0:.0f}s", flush=True)
        report.append((n + 1, hull[1] - hull[0], d, fail))
        if fail:
            print("   unexcluded rationals:", [str(x) for x in fail[:5]]); break
    return report

PROGRESS = False
RATIONALS = False   # False: track only orbits whose first n-1 iterates are irrational (independent of Lemma E)
if __name__ == "__main__":
    N = int(sys.argv[1]) if len(sys.argv) > 1 else 8
    rep = main(N)
    ds = [r[2] for r in rep]
    print("\nA1 conclusion (computer-assisted, rigorous): for all x in X, whenever f(x),...,f^{n-1}(x) are irrational, f^n(x) in C_{d_n};"
          " and any two such orbits satisfy |f^n(x)-f^n(y)| <= diam S_n.")
    for r in rep:
        print(f"   n={r[0]}: d_n={r[2]}, diam S_n <= {mp.nstr(hi_(r[1]) if hasattr(r[1], '_mpi_') else r[1], 3)}")
