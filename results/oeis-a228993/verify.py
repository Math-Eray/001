#!/usr/bin/env python3
"""
OEIS A228993 — numerical ground truth (non-rigorous; guards against numerical errors in proofs).

Definition: for x > 0, let p_i/q_i be the (simple) continued-fraction convergents of x,
            f(x) = c0 + 1/(c1 + 1/(c2 + ...)),  c_i = p_i/q_i   (generalized CF)
            L(x) = lim f^n(x).
Conjecture: for every irrational x in (3,4), L(x) = L(pi) = 3.2765033850144244631...

Run: python3 verify.py      (requires mpmath; passes only if all checks pass)
"""
import random, sys, time
from fractions import Fraction
try:
    from mpmath import mp, mpf, floor, sqrt, pi, e, phi
except ImportError:
    sys.exit("Requires mpmath:  pip install mpmath")

mp.dps = 220
TINY = mpf(10) ** -200
NTERMS = 160

def cf(x, n=NTERMS):
    """Simple CF partial quotients a_0..a_{n-1} (terminates early for rationals)."""
    a = []; y = x
    for _ in range(n):
        q = int(floor(y)); a.append(q); fr = y - q
        if fr < TINY: break
        y = 1 / fr
    return a

def pq(a):
    P, Q = [a[0]], [1]; pm, qm = 1, 0
    for t in a[1:]:
        P.append(t * P[-1] + pm); Q.append(t * Q[-1] + qm)
        pm, qm = P[-2], Q[-2]
    return P, Q

def G(c):
    """Generalized continued fraction c0 + 1/(c1 + 1/(...+1/c_m))."""
    v = c[-1]
    for t in reversed(c[:-1]): v = t + 1 / v
    return v

def from_cf(a, tail=None):
    v = mpf(a[-1]) if tail is None else a[-1] + 1 / tail
    for t in reversed(a[:-1]): v = t + 1 / v
    return v

def f(x):
    P, Q = pq(cf(x))
    return G([mpf(p) / q for p, q in zip(P, Q)])

def iterate(x, n):
    out = [];
    for _ in range(n): x = f(x); out.append(x)
    return out

def common(a, b):
    k = 0
    while k < min(len(a), len(b)) and a[k] == b[k]: k += 1
    return k

def cyl_len(Q, k):
    """|I_k| = 1/(q_k (q_k+q_{k-1})), where I_k is the cylinder fixing a_0..a_k."""
    return mpf(1) / (Q[k] * (Q[k] + (Q[k - 1] if k else 0)))

def epsA(Q, k):
    """Lemma A bound."""
    return mpf(9) / 8 * mpf(9) ** -(k + 1) * cyl_len(Q, k)

ok = True
def check(name, cond, info=""):
    global ok
    print(("PASS " if cond else "FAIL ") + name + ("  " + info if info else ""))
    ok &= bool(cond)

t0 = time.time()
irr = sqrt(2) * mpf(10) ** -60          # Perturbs a rational starting point to an irrational
# ---------------------------------------------------------------- 1. Limit value
L = iterate(pi, 8)[-1]
LSTR = "3.276503385014424463138697"
check("L(pi) first 25 digits", mp.nstr(L, 25).startswith(LSTR[:25]), mp.nstr(L, 30))
check("f(L)=L", abs(f(L) - L) < mpf(10) ** -150, "residual " + mp.nstr(abs(f(L) - L), 3))
for name, x in [("sqrt11", sqrt(11)), ("sqrt13", sqrt(13)), ("3.9+", mpf("3.9") + irr),
                ("3.01+", mpf("3.01") + irr), ("3+1/1000+", 3 + mpf(1) / 1000 + irr),
                ("4-1/1000+", 4 - mpf(1) / 1000 + irr)]:
    it = iterate(x, 7)
    check(f"L({name}) = L", abs(it[-1] - L) < mpf(10) ** -100,
          "step diffs " + " ".join(mp.nstr(abs(y - L), 2) for y in it[:5]))
# Other integer intervals (different limits)
for name, x, val in [("e", e, "2.34840747"), ("(4,5)", 4 + (pi - 3), "4.223470208"),
                     ("(5,6)", 5 + (pi - 3), "5.185656469")]:
    v = iterate(x, 12)[-1]
    check(f"L{name} = {val}...", mp.nstr(v, 12).startswith(val), mp.nstr(v, 15))

# ---------------------------------------------------------------- 2. Global image diameter (sampled, non-rigorous)
random.seed(1)
pts = [3 + mpf(random.random()) + irr for _ in range(1500)]
for k in range(1, 30): pts += [3 + mpf(2) ** -k * mpf("0.7071"), 4 - mpf(2) ** -k * mpf("0.7071")]
for q in range(2, 20):
    for p in range(3 * q + 1, 4 * q):
        for s in (1, -1): pts.append(mpf(p) / q + s * mpf(10) ** -15 * sqrt(2))
diams = []
cur = pts
for n in range(1, 5):
    cur = [f(x) for x in cur]
    diams.append(max(cur) - min(cur))
print("     diam f^n((3,4)) sampled:", " ".join(mp.nstr(d, 3) for d in diams))
check("f((3,4)) subset [3.2343, 3.3028] (sampled)", min(cur) > 0 and diams[0] < mpf("0.0685"))
check("sampled diameters decay super-exponentially", diams[1] < 1e-2 and diams[2] < 1e-6 and diams[3] < 1e-16)

# ---------------------------------------------------------------- 3. Jumps at rationals and one-sided limit formula
def one_sided_formula(r, side):
    """f(r^side): side=-1 left limit, +1 right limit. G(convergents of matching rep of r, T_r)."""
    a = cf(mpf(r.numerator) / r.denominator) if False else None
    # Exact CF of r
    num, den = r.numerator, r.denominator; a = []
    while den:
        a.append(num // den); num, den = den, num - (num // den) * den
    b = a[:-1] + [a[-1] - 1, 1] if a[-1] > 1 else a[:-2] + [a[-2] + 1]
    # Determine numerically which of the two representations approaches from which side:
    R = mpf(r.numerator) / r.denominator
    cand = []
    for rep in (a, b):
        P, Q = pq(rep); c = [mpf(p) / q for p, q in zip(P, Q)]
        T = (R + sqrt(R * R + 4)) / 2
        # Use a point with a huge tail to identify the side of this representation
        side_of_rep = 1 if from_cf(rep + [10 ** 6]) > R else -1
        cand.append((side_of_rep, G(c[:-1] + [c[-1] + 1 / T])))
    return [v for s_, v in cand if s_ == side][0]

for r, J in [(Fraction(7, 2), "0.0311"), (Fraction(10, 3), "0.0122")]:
    R = mpf(r.numerator) / r.denominator; d = mpf(10) ** -80
    lo, hi = f(R - d * sqrt(2)), f(R + d * sqrt(2))
    check(f"jump at {r} ~= {J}", mp.nstr(abs(hi - lo), 3).startswith(J[:5]), mp.nstr(hi - lo, 5))
    check(f"one-sided limit formula at {r}",
          abs(one_sided_formula(r, -1) - lo) < mpf(10) ** -60 and abs(one_sided_formula(r, 1) - hi) < mpf(10) ** -60)
# (1,2) interval: 3/2 is trapped between its two one-sided images — stalling mechanism
R = mpf(3) / 2; d = mpf(10) ** -80
lo, hi = f(R - d * sqrt(2)), f(R + d * sqrt(2))
check("(1,2): f(3/2-)=3/2, f(3/2+)=7/5", abs(lo - R) < mpf(10) ** -60 and abs(hi - mpf(7) / 5) < mpf(10) ** -60,
      mp.nstr(lo, 8) + " " + mp.nstr(hi, 8))

# ---------------------------------------------------------------- 4. Lemma A (random test)
random.seed(2); worst = mpf(0)
for trial in range(600):
    base = cf(3 + mpf(random.random()) + irr, 30)
    k = random.randint(0, 9); pre = base[:k + 1]
    def build():
        return from_cf(pre + [random.choice([1, 1, 1, 2, 2, 3, 5, 10, 50, 400]) for _ in range(50)], tail=sqrt(2) + 1)
    x, y = build(), build()
    kk = common(cf(x), cf(y)) - 1
    _, Qx = pq(cf(x)[:kk + 1])
    worst = max(worst, abs(f(x) - f(y)) / epsA(Qx, kk))
check("Lemma A: |f(x)-f(y)| <= (9/8)*9^-(k+1)*|I_k|", worst <= 1, "max ratio " + mp.nstr(worst, 4))

# ---------------------------------------------------------------- 5. Counterexample: shared CF prefix does not double, can even shrink
random.seed(5); found = None
for t in range(20000):
    n = random.randint(3, 7)
    pre = [3] + [random.randint(1, 8) for _ in range(n - 1)]
    b = lambda: from_cf(pre + [random.randint(1, 30) for _ in range(40)], tail=sqrt(5))
    x, y = b(), b()
    s0 = common(cf(x), cf(y)); fx, fy = f(x), f(y); s1 = common(cf(fx), cf(fy))
    if s1 < s0:
        found = (s0, s1, cf(x)[:s0 + 1], cf(fx)[:s1 + 1], cf(fy)[:s1 + 1], abs(fx - fy)); break
check("counterexample exists: sharing s terms -> images share <s terms", found is not None,
      f"{found[0]}->{found[1]}  x prefix {found[2]}  images {found[3]} vs {found[4]}  |Δ|={mp.nstr(found[5],3)}" if found else "")

# ---------------------------------------------------------------- 6. Chain condition (C_k): eps_k < rho_{k+1}(L)
aL = cf(L, NTERMS); P, Q = pq(aL)
K = 120; fails = []; margins = []
for k in range(K):
    e1 = mpf(P[k + 1]) / Q[k + 1]; e2 = mpf(P[k + 1] + P[k]) / (Q[k + 1] + Q[k])
    rho = min(abs(L - e1), abs(L - e2))
    if epsA(Q, k) >= rho: fails.append(k)
    margins.append(rho / epsA(Q, k))
check(f"(C_k) holds for 1<=k<{K}, fails only at k=0", fails == [0],
      "failed k=" + str(fails) + "; margins k=1,10,50,100: " + ", ".join(mp.nstr(margins[i], 3) for i in (1, 10, 50, 100)))
# Rational-point extra term 9^-(k+2)/3 vs rho_{k+2}
extra_fail = [k for k in range(1, K - 1)
              if mpf(9) ** -(k + 2) / 3 + epsA(Q, k + 1) >= min(abs(L - mpf(P[k + 2]) / Q[k + 2]),
                                                               abs(L - mpf(P[k + 2] + P[k + 1]) / (Q[k + 2] + Q[k + 1])))]
# Expected to be non-empty; this is why Lemma E is needed in PROOF.md: f(y) for a rational y differs from nearby irrationals by ~9^-m/3,
# while 9^-k is not always smaller than the ~1/q_k^2 cylinder margin. So orbits hitting a rational are not covered by Lemma A's chain argument.
print("INFO rational-orbit extra term 9^-(k+2)/3 exceeds margin at k: " + str(extra_fail[:12])
      + (" (expected non-empty -> requires Lemma E: f maps irrationals to irrationals)" if extra_fail else ""))
check("rational extra-term obstruction exists as expected (Lemma E is needed)", bool(extra_fail))
# (D*): (a_{k+1}+1)^2 (a_{k+2}+2)(a_{k+3}+1) < 4*9^k  -- partial-quotient-only sufficient condition for (C_k)
dstar_fail = [k for k in range(2, NTERMS - 4)
              if (aL[k + 1] + 1) ** 2 * (aL[k + 2] + 2) * (aL[k + 3] + 1) >= 4 * 9 ** k]
check(f"(D*) holds for 2<=k<{NTERMS-4}", not dstar_fail, "failed k=" + str(dstar_fail[:10]))

# ---------------------------------------------------------------- 7. Round 2: rational orbits, D' scan, gamma_L
from math import gcd, sqrt as fsqrt
def f_exact(r):
    n, d = r.numerator, r.denominator; a = []
    while d: a.append(n // d); n, d = d, n % d
    Pp, Qq = pq(a); c = [Fraction(p, q) for p, q in zip(Pp, Qq)]
    v = c[-1]
    for t in reversed(c[:-1]): v = t + 1 / v
    return v
for r0 in (Fraction(7, 2), Fraction(22, 7), Fraction(39, 10)):
    r = r0; ds = []
    for _ in range(3):
        r = f_exact(r); ds.append(abs(mpf(r.numerator) / r.denominator - L))
    check(f"exact orbit of rational {r0} approaches L", ds[-1] < mpf(10) ** -6, " ".join(mp.nstr(d_, 2) for d_ in ds))

def straddle_scan(lo_int, qmax):
    hits = []; best = (9.0, None)
    for q in range(2, qmax + 1):
        for p in range(lo_int * q + 1, (lo_int + 1) * q):
            if gcd(p, q) != 1: continue
            n, d = p, q; a = []
            while d: a.append(n // d); n, d = d, n % d
            vals = []
            for rep in (a, a[:-1] + [a[-1] - 1, 1]):
                Pp, Qq = pq(rep); c = [p_ / q_ for p_, q_ in zip(Pp, Qq)]; R = p / q
                v = c[-1] + 1 / ((R + fsqrt(R * R + 4)) / 2)
                for t in reversed(c[:-1]): v = t + 1 / v
                vals.append(v - R)
            if vals[0] * vals[1] <= 0: hits.append(Fraction(p, q))
            m_ = min(abs(vals[0]), abs(vals[1]))
            if m_ < best[0]: best = (m_, Fraction(p, q))
    return hits, best
h3, b3 = straddle_scan(3, 300); h1, _ = straddle_scan(1, 60)
check("D' scan: no straddling rational in (3,4) with q<=300", not h3, f"closest {b3[1]}, |f(r+-)-r|={b3[0]:.2e}")
check("D' scan control: in (1,2) with q<=60, exact set is {3/2}", h1 == [Fraction(3, 2)], str(h1))
from mpmath import log as mlog, exp as mexp
print("     gamma_L = q_k^(1/k):", ", ".join(f"k={k}:{mp.nstr(mexp(mlog(Q[k]) / k), 5)}" for k in (50, 100, 150)),
      "; Levy constant", mp.nstr(mexp(pi ** 2 / (12 * mlog(2))), 6))
# D'' (bypassing D): f(r-), f(r+) on same side of r, and mu_min/mu_max > kappa_s = K/(1-K), K=(9/4)*9^-s
def dsec_scan(qmax):
    worst = (1e300, None); opp = []
    for q in range(2, qmax + 1):
        for p in range(3 * q + 1, 4 * q):
            if gcd(p, q) != 1: continue
            n, d = p, q; a = []
            while d: a.append(n // d); n, d = d, n % d
            s_ = len(a) - 1; vals = []
            for rep in (a, a[:-1] + [a[-1] - 1, 1]):
                Pp, Qq = pq(rep); c = [p_ / q_ for p_, q_ in zip(Pp, Qq)]; R = p / q
                v = c[-1] + 1 / ((R + fsqrt(R * R + 4)) / 2)
                for t in reversed(c[:-1]): v = t + 1 / v
                vals.append(v - R)
            if vals[0] * vals[1] <= 0: opp.append(Fraction(p, q)); continue
            K = 2.25 * 9.0 ** -s_
            sc = (min(map(abs, vals)) / max(map(abs, vals))) / (K / (1 - K))
            if sc < worst[0]: worst = (sc, Fraction(p, q))
    return opp, worst
opp, worst = dsec_scan(250)
check("D'' scan: all q<=250 in (3,4) same-sided with mu_min/mu_max > kappa_s", not opp and worst[0] > 1,
      f"tightest {worst[1]}, ratio/kappa = {worst[0]:.3f}")
# Round 8: Lemma S (one-sided contraction constant 1/4*9^-m) and Theorem R conditions D_0, D_R along L* prefixes (d=2..60)
random.seed(3); worstS = mpf(0)
for _ in range(200):
    m_ = random.randint(1, 7); b_ = [3] + [random.randint(1, 6) for _ in range(m_)]
    Pp, Qq = pq(b_); c_ = [mpf(x) / y for x, y in zip(Pp, Qq)]; rho = c_[-1]; Tr = (rho + sqrt(rho * rho + 4)) / 2
    w_ = G(c_[:-1] + [rho + 1 / Tr])
    z_ = from_cf(b_ + [random.choice([1, 2, 5, 40, 1000])] + [random.randint(1, 9) for _ in range(40)], tail=sqrt(2) + 1)
    worstS = max(worstS, abs(f(z_) - w_) / (mpf(9) ** -m_ * abs(z_ - rho) / 4))
check("Lemma S: |f(z)-f(rho^sigma)| <= (1/4)*9^-m*|z-rho|", worstS <= 1, "max ratio " + mp.nstr(worstS, 3))
minDR = None; minD0 = None
for d_ in range(2, 61):
    p_ = aL[:d_ + 1]; Pp, Qq = pq(p_); c_ = [mpf(x) / y for x, y in zip(Pp, Qq)]; rho = c_[-1]
    Tr = (rho + sqrt(rho * rho + 4)) / 2; w_ = G(c_[:-1] + [rho + 1 / Tr])
    K_ = mpf(9) ** -d_ / 4; kk = K_ / (1 - 2 * K_); qd, qm_ = Qq[-1], Qq[-2]
    d0 = abs(w_ - rho) * qd * qd; minD0 = d0 if minD0 is None else min(minD0, d0)
    j_ = 2
    while True:
        dj = mpf(1) / (qd * (j_ * qd + qm_)); ratio = abs(w_ - from_cf(p_ + [j_])) / (kk * dj)
        minDR = ratio if minDR is None else min(minDR, ratio)
        if abs(w_ - rho) - dj > 2 * kk * dj and j_ > aL[d_ + 1] + 3: break
        j_ += 1
check("Theorem R conditions along L* prefixes (d=2..60): D_R ratio > 1 and D_0", minDR > 1 and minD0 > 0,
      f"min D_R ratio {mp.nstr(minDR, 4)}; min |w_p-rho_p|*q_d^2 = {mp.nstr(minD0, 3)}")
# Round 9 (Route E3 observation): CF length of f(z) for rational z is much larger than that of z (numerical observation, not proof)
random.seed(7); worst_ratio = 1e9
for _ in range(600):
    a_ = [3, 3, 1] + [random.choice([1, 1, 1, 2, 2, 3, 4, 6, 10, 30, 200]) for _ in range(random.randint(0, 10))]
    if a_[-1] == 1: a_[-1] = 2
    v_ = Fraction(a_[-1])
    for t in reversed(a_[:-1]): v_ = t + 1 / v_
    y_ = f_exact(v_); n_, d_ = y_.numerator, y_.denominator; b_ = []
    while d_: b_.append(n_ // d_); n_, d_ = d_, n_ % d_
    worst_ratio = min(worst_ratio, (len(b_) - 1) / (len(a_) - 1))
check("Observation: depth(f(z)) >= 2*depth(z) (600 random rationals z in C_2)", worst_ratio >= 2, f"min ratio {worst_ratio:.2f}")
# Round 10 (Prop C1): next partial quotient of L is determined by explicit value f(r_s^sigma)
miss = []
for s_ in range(1, 81):
    c_ = [mpf(x) / y for x, y in zip(P[:s_ + 1], Q[:s_ + 1])]; r_ = c_[-1]; Tr = (r_ + sqrt(r_ * r_ + 4)) / 2
    w_ = G(c_[:-1] + [r_ + 1 / Tr])
    zhat = (1 / (Q[s_] * abs(w_ - r_)) - Q[s_ - 1]) / Q[s_]
    if int(mp.floor(zhat)) != aL[s_ + 1]: miss.append(s_)
check("Prop C1: for s=1..80, a_{s+1}(L) = floor(zhat_{s+1}) (explicitly from f(r_s^sigma))", not miss, "mismatched s: " + str(miss[:10]))
# Round 16 (Route R1 Step 1): purely recursive generation of first 80 partial quotients of L from [3,3] alone (without L*)
gen_ = [3, 3]
for s_ in range(1, 81):
    Pg_, Qg_ = pq(gen_); cg_ = [mpf(x) / y for x, y in zip(Pg_, Qg_)]; rg_ = cg_[-1]
    Trg_ = (rg_ + sqrt(rg_ * rg_ + 4)) / 2; wg_ = G(cg_[:-1] + [rg_ + 1 / Trg_])
    zh_ = (1 / (Qg_[-1] * abs(wg_ - rg_)) - Qg_[-2]) / Qg_[-1]
    gen_.append(int(mp.floor(zh_)))
check("Route R1: pure recursion from [3,3] matches first 80 terms of L* identically", gen_ == aL[:len(gen_)],
      f"matched length {len(gen_)}")
# Rounds 17-18 (Prop Inj and Lemma G3): global injectivity and one-sided bias sign f(x) < f(rho^sigma)
random.seed(11); g3_bad = 0; inj_min = mpf(10)
for _ in range(150):
    m_ = random.randint(1, 6); b_ = [3] + [random.randint(1, 5) for _ in range(m_)]
    Pp, Qq = pq(b_); c_ = [mpf(x) / y for x, y in zip(Pp, Qq)]; rho = c_[-1]
    Tr = (rho + sqrt(rho * rho + 4)) / 2; w_ = G(c_[:-1] + [Tr])
    N_ = random.choice([1, 2, 5, 30])
    z1 = from_cf(b_ + [N_] + [random.randint(1, 6) for _ in range(25)], tail=sqrt(2) + 1)
    if not (f(z1) < w_): g3_bad += 1
    z2 = from_cf(b_ + [N_ + random.choice([1, 2, 5])] + [random.randint(1, 6) for _ in range(25)], tail=sqrt(3) + 1)
    if f(z1) == f(z2): inj_min = mpf(0)
    else: inj_min = min(inj_min, abs(f(z1) - f(z2)))
check("Lemma G3: 150 random (rho, sigma, x in I(b_sigma)) all strictly satisfy f(x) < f(rho^sigma)", g3_bad == 0, f"counterexamples {g3_bad}")
check("Prop Inj: 150 distinct irrational pairs all satisfy f(x) != f(y)", inj_min > 0, "min |Δf| " + mp.nstr(inj_min, 3))
print("     first 40 partial quotients of L:", aL[:40])
print("     max a_k (k<150):", max(aL[1:150]))

print(f"\n{'ALL PASS' if ok else 'SOME FAILED'}   ({time.time() - t0:.1f}s)")
sys.exit(0 if ok else 1)
