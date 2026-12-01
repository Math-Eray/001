#!/usr/bin/env python3
"""
Numerical verification script for OEIS A229350 / A228993 on (1,2), paired with PROOF12.md.

Verifies:
  1. Explicit rational bounds for the three cases (Lemmas 12.1, 12.2, 12.3) and broad irrational sampling;
  2. Full-basin contraction constant <= 55/348 and exact asymptotic contraction ratio 1/20 (Proposition 12.4);
  3. Representative irrational orbits (phi, sqrt(2), pi/2, e-1, 1.01+d, 1.9+d, near-endpoint points) all converge to 3/2 from the left;
  4. Rational-point isolation counterexamples: f([1;2,N]) -> 19/13 does not contract, f^3(10/7) > 3/2 escapes (4/3, 3/2);
  5. (1,2) E-loc constants and canonical Pythagorean one-sided limits (3/2^-, 3/2^+).

Run: python3 verify12.py   (exits 0 if all checks pass)
"""
import sys, time
from fractions import Fraction as Fr
import mpmath as mp

mp.mp.dps = 120
t0 = time.time()

def cf_terms(x, n=90):
    a = []
    y = x
    for _ in range(n):
        k = int(mp.floor(y))
        a.append(k)
        rem = y - k
        if rem < mp.mpf('1e-100'):
            break
        y = 1 / rem
    return a

def convergents(a):
    p0, p1 = mp.mpf(1), mp.mpf(a[0])
    q0, q1 = mp.mpf(0), mp.mpf(1)
    cs = [p1 / q1]
    for k in a[1:]:
        p0, p1 = p1, k * p1 + p0
        q0, q1 = q1, k * q1 + q0
        cs.append(p1 / q1)
    return cs

def f_val(x, n=90):
    a = cf_terms(x, n)
    cs = convergents(a)
    t = cs[-1]
    for c in reversed(cs[:-1]):
        t = c + 1 / t
    return t

def f_exact(r: Fr) -> Fr:
    n, d = r.numerator, r.denominator
    a = []
    while d:
        a.append(n // d)
        n, d = d, n % d
    p0, p1 = 1, a[0]
    q0, q1 = 0, 1
    cs = [Fr(p1, q1)]
    for k in a[1:]:
        p0, p1 = p1, k * p1 + p0
        q0, q1 = q1, k * q1 + q0
        cs.append(Fr(p1, q1))
    t = cs[-1]
    for c in reversed(cs[:-1]):
        t = c + Fr(1, t)
    return t

ok = True
def check(name, cond, info=""):
    global ok
    print(("PASS " if cond else "FAIL ") + name + ("  " + info if info else ""))
    sys.stdout.flush()
    ok &= bool(cond)

# 1. Rational arithmetic constant checks (Lemmas 12.1-12.3)
check("Arithmetic constants: 4/3 < 53/38 < 129/91 < 3/2",
      Fr(4, 3) < Fr(53, 38) < Fr(129, 91) < Fr(3, 2),
      f"53/38-4/3={Fr(53,38)-Fr(4,3)}, 3/2-129/91={Fr(3,2)-Fr(129,91)}")
check("Arithmetic constants: invariant interval [3/2,2] exact for [1,4/3]",
      Fr(1) + Fr(1, Fr(2)) == Fr(3, 2) and Fr(4, 3) + Fr(1, Fr(3, 2)) == Fr(2))
check("Arithmetic constants: A2=20/11, contraction constant 55/348 < 1/6",
      Fr(4, 3) + Fr(1, Fr(3, 2) + Fr(1, Fr(4, 3) + Fr(1, Fr(3, 2) + Fr(3, 4)))) == Fr(20, 11)
      and Fr(55, 348) < Fr(1, 6),
      f"55/348={float(Fr(55,348)):.6f}")

# 2. Lemma 12.1: right side (3/2, 2)\Q lands in [53/38, 129/91] in one step
lo1, hi1 = mp.mpf(53) / 38, mp.mpf(129) / 91
mn1, mx1 = mp.mpf(10), mp.mpf(0)
delta = mp.pi / mp.mpf('1e9')
right_pts = [mp.mpf('1.5') + mp.mpf(i) / 400 + delta for i in range(1, 200)]
right_pts += [mp.mpf('1.5') + mp.mpf('1e-8') * mp.pi, mp.mpf(2) - mp.mpf('1e-8') * mp.pi]
for x in right_pts:
    y = f_val(x)
    mn1, mx1 = min(mn1, y), max(mx1, y)
check("Lemma 12.1: right-side (3/2,2)\\Q samples land in [53/38, 129/91] in 1 step",
      mn1 >= lo1 and mx1 <= hi1,
      f"observed [{float(mn1):.6f}, {float(mx1):.6f}] subset [{float(lo1):.6f}, {float(hi1):.6f}]")

# 3. Lemma 12.2: far-left (1, 4/3)\Q enters (3/2, 5/3) in 1 step and [53/38, 129/91] in 2 steps
mn2, mx2, mn2b, mx2b = mp.mpf(10), mp.mpf(0), mp.mpf(10), mp.mpf(0)
left_pts = [mp.mpf(1) + mp.mpf(i) / 600 + delta for i in range(1, 200)]
left_pts += [mp.mpf(1) + mp.mpf('1e-8') * mp.pi, mp.mpf(4)/3 - mp.mpf('1e-8') * mp.pi]
for x in left_pts:
    y1 = f_val(x)
    y2 = f_val(y1)
    mn2, mx2 = min(mn2, y1), max(mx2, y1)
    mn2b, mx2b = min(mn2b, y2), max(mx2b, y2)
check("Lemma 12.2: far-left (1,4/3)\\Q enters (3/2,5/3) in 1 step and [53/38,129/91] in 2 steps",
      mn2 > mp.mpf('1.5') and mx2 < mp.mpf(5)/3 and mn2b >= lo1 and mx2b <= hi1,
      f"f1 in [{float(mn2):.6f},{float(mx2):.6f}], f2 in [{float(mn2b):.6f},{float(mx2b):.6f}]")

# 4. Lemma 12.3 & Prop 12.4: (4/3, 3/2)\Q self-map, contraction <= 55/348, asymptotic ratio -> 1/20
kappa = mp.mpf(55) / 348
min_r, max_r = mp.mpf(10), mp.mpf(-10)
basin_ok = True
for N in [1, 2, 3, 5, 10, 50, 500, 5000]:
    for eps in [mp.mpf('1e-6'), mp.mpf('0.2'), mp.mpf('0.7'), mp.mpf('0.999999')]:
        tail = eps + mp.mpf('1e-12') * mp.pi
        if tail >= 1:
            tail = 1 - mp.mpf('1e-7') * mp.pi
        x = 1 + 1 / (2 + 1 / (N + tail))
        y = f_val(x)
        if not (mp.mpf(4)/3 < y < mp.mpf('1.5')):
            basin_ok = False
        r = (mp.mpf('1.5') - y) / (mp.mpf('1.5') - x)
        min_r, max_r = min(min_r, r), max(max_r, r)
check("Lemma 12.3: (4/3,3/2)\\Q self-map with contraction ratio <= 55/348",
      basin_ok and min_r > 0 and max_r <= kappa,
      f"observed ratio [{float(min_r):.6f}, {float(max_r):.6f}] <= {float(kappa):.6f}")

# Asymptotic ratio 1/20
asym_errs = []
for N in [10**2, 10**4, 10**6]:
    x = 1 + 1 / (2 + 1 / (N + mp.pi / 10))
    y = f_val(x)
    ratio = (mp.mpf('1.5') - y) / (mp.mpf('1.5') - x)
    asym_errs.append((N, float(abs(ratio - mp.mpf('0.05')))))
check("Proposition 12.4: contraction ratio tends to 1/20 as x -> (3/2)^-",
      asym_errs[-1][1] < 1e-6 and asym_errs[0][1] > asym_errs[1][1] > asym_errs[2][1],
      f"|ratio - 0.05| = {[(n, f'{e:.2e}') for n, e in asym_errs]}")

# 5. Representative orbit checks (Theorem 12)
orbits = {
    "phi": (1 + mp.sqrt(5)) / 2,
    "sqrt(2)": mp.sqrt(2),
    "pi/2": mp.pi / 2,
    "e-1": mp.e - 1,
    "1.01+d": mp.mpf('1.01') + mp.pi * mp.mpf('1e-9'),
    "1.9+d": mp.mpf('1.9') + mp.pi * mp.mpf('1e-9'),
    "1+1e-10*pi": 1 + mp.mpf('1e-10') * mp.pi,
    "2-1e-10*pi": 2 - mp.mpf('1e-10') * mp.pi,
}
all_conv = True
summary = []
for name, x0 in orbits.items():
    x = x0
    for step in range(8):
        x = f_val(x)
        if step >= 2 and not (mp.mpf(4)/3 < x < mp.mpf('1.5')):
            all_conv = False
    err8 = float(mp.mpf('1.5') - x)
    if not (0 < err8 < 1e-8):
        all_conv = False
    summary.append(f"{name}:{err8:.1e}")
check("Theorem 12: 8 representative irrational orbits enter (4/3,3/2) in <=2 steps and error < 1e-8 after 8 steps",
      all_conv, ", ".join(summary[:4]))

# 6. Rational-point counterexamples (why (A') cannot cover rationals)
r_big = Fr(301, 201)  # [1; 2, 100]
f_big = f_exact(r_big)
r_esc = Fr(10, 7)     # [1; 2, 3]
for _ in range(3):
    r_esc = f_exact(r_esc)
check("Rational isolation: f([1;2,100]) jumps back to ~19/13 and f^3(10/7) > 3/2 escapes basin",
      abs(float(f_big) - 19/13) < 5e-4 and r_esc > Fr(3, 2),
      f"f(301/201)={float(f_big):.6f}, f^3(10/7)={float(r_esc):.6f}")

# 7. Exact one-sided limit checks
check("One-sided limits: f(3/2^-)=3/2, f(3/2^+)=7/5",
      abs(f_val(mp.mpf('1.5') - mp.mpf('1e-12')*mp.pi) - mp.mpf('1.5')) < 1e-10
      and abs(f_val(mp.mpf('1.5') + mp.mpf('1e-12')*mp.pi) - mp.mpf('1.4')) < 1e-10)

# 8. Theorem 12.5: global strict injectivity (3 main branches disjoint + (1,4/3) sub-branch separation + random pairs)
import random
phi = (1 + mp.sqrt(5)) / 2
alg_ok = (Fr(129, 91) < Fr(3077, 2088) < Fr(3, 2) < Fr(5, 3))
for N in range(1, 40):
    lN = Fr(N + 2, N + 1); hN = Fr(N + 1, N)
    lN1 = Fr(N + 3, N + 2); hN1 = Fr(N + 2, N + 1)
    SN1 = lN1**2 + 4 * lN1 / hN1
    RN = hN**2 + 4 * hN / lN
    if SN1 != 5 + Fr(2*N + 1, (N + 2)**2) or RN - SN1 > Fr(12, N*(N + 2)):
        alg_ok = False
    AN1 = (mp.mpf(lN1.numerator)/lN1.denominator + mp.sqrt(mp.mpf(SN1.numerator)/SN1.denominator)) / 2
    BN = (mp.mpf(hN.numerator)/hN.denominator + mp.sqrt(mp.mpf(RN.numerator)/RN.denominator)) / 2
    if not (AN1 > phi and BN > phi and (1/AN1 - 1/BN) < mp.mpf(1)/(N*(N + 1))):
        alg_ok = False
check("Theorem 12.5: 3 main branches pairwise disjoint and all (1,4/3) branch-separation identities hold", alg_ok,
      f"129/91={float(Fr(129,91)):.4f} < 3077/2088={float(Fr(3077,2088)):.4f} < 3/2")

random.seed(2026)
min_df_12 = mp.mpf(10)
for _ in range(150):
    a1 = random.choice([1, 2, 3, 4, 5, 10, 50])
    pref = [1, a1] + [random.randint(1, 5) for _ in range(random.randint(0, 4))]
    N_ = random.randint(1, 8)
    tail1 = pref + [N_] + [random.randint(1, 5) for _ in range(25)]
    tail2 = pref + [N_ + random.choice([1, 2, 4])] + [random.randint(1, 5) for _ in range(25)]
    def from_cf_tail(a, tail):
        v = tail
        for t in reversed(a): v = t + 1 / v
        return v
    x1 = from_cf_tail(tail1, mp.sqrt(2) + 1)
    x2 = from_cf_tail(tail2, mp.sqrt(3) + 1)
    min_df_12 = min(min_df_12, abs(f_val(x1) - f_val(x2)))
check("Theorem 12.5: 150 distinct irrational pairs in (1,2)\\Q all satisfy f(x) != f(y)",
      min_df_12 > 0, "min |Δf| " + mp.nstr(min_df_12, 3))

# 9. Rational depth-drop counterexample: 77/53 = [1;2,4,1,4] (depth 4) -> 130/87 = [1;2,43] (depth 2)
r_drop = Fr(77, 53)
f_drop = f_exact(r_drop)
def cf_len_fr(r: Fr):
    n, d = r.numerator, r.denominator; k = 0
    while d: n, d = d, n % d; k += 1
    return k - 1
check("Rational depth-drop counterexample: depth(77/53)=4 -> depth(f(77/53))=2 (f=130/87=[1;2,43])",
      f_drop == Fr(130, 87) and cf_len_fr(r_drop) == 4 and cf_len_fr(f_drop) == 2)

print(f"\n{'ALL CHECKS PASSED (verify12.py)' if ok else 'SOME CHECKS FAILED (verify12.py)'}   ({time.time()-t0:.1f}s)")
sys.exit(0 if ok else 1)
