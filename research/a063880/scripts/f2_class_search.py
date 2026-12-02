"""Track B: exclusion of |F|=2 solutions at infinity for WHOLE 2-adic exponent classes.

Equation (target T, default 100/91, all primes >= 5, distinct):
    r(p,e) r(q,f) prod_{s in S} s/(s-1) = T,   S nonempty,
with a(e) = alpha, a(f) = beta fixed, where a(e) = v2(r(p,e)) = -1 (e even), v2(e+1)-1 (e odd)
(Lemma B2).  Exponent class of alpha:
    alpha = -1 : e in {2,4,6,...};   alpha >= 0 : e = 2^(alpha+1)(2i+1) - 1, e >= 2.
2-adic balance (Lemma B2) forces  sum_S v2(s-1) = alpha + beta - v2(T) =: K, so 1 <= |S| <= K.

Method (generalises the audited repo script a063880_rigorous_odd.py):
  component = (label, prime, kind) with label in {E,F,S};
     E/F kind = ('x', e): exact exponent e;  ('b', i): every exponent of the class with index >= i,
     ratio in [r(p, e_i), p/(p-1))  (strict upper bound);   S: exact factor s/(s-1).
  lo/hi = product bounds; exact Fractions only.
  * hi < T needed to add more components (remaining factors are > 1)... standard interval logic.
  * Degenerate node: hi == T with a big component and m > 0: we do NOT cap silently; such a node is
    refined up to MAXREF times and otherwise reported INCONCLUSIVE.
  * m = 1 windows use r(y,e) - 1 > 1/(y+1) (any e >= 2) and r(y,e) < y/(y-1).
Verdict COMPLETE only if no node was left open.

Usage: python -I f2_class_search.py alpha beta [Tnum Tden pmin]
"""
import sys, os, time
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from fractions import Fraction as Fr
from math import isqrt
from a063880lib import is_prime_certain, vp, euler_decode, primes_upto

sys.setrecursionlimit(100000)
def sig(x, e): return (x ** (e + 1) - 1) // (x - 1)
def rr(x, e): return Fr(sig(x, e), 1 + x ** e)
def lim(x): return Fr(x, x - 1)

def cls_exp(alpha, i):
    """i-th exponent (i>=0) of the class alpha"""
    if alpha == -1:
        return 2 * (i + 1)
    base = 2 ** (alpha + 1)
    # e = base*(2j+1) - 1 >= 2
    j0 = 0 if base - 1 >= 2 else 1
    return base * (2 * (i + j0) + 1) - 1

SMALLP = primes_upto(10 ** 5)
MAXREF = 200
WCAP = int(os.environ.get('WCAP', '2000000'))
USE_LEMMAS = os.environ.get('LEMMAS', '1') == '1'
SS2_REFINE_THRESHOLD = 10000
NEXACT = 2   # exact exponents tried before the big class

def run(alpha, beta, T=Fr(100, 91), pmin=5, deadline=None):
    K = alpha + beta - (vp(T.numerator, 2) - vp(T.denominator, 2))
    st = {"K": K, "nodes": 0, "sols": [], "open": [], "degenerate": 0}
    if K < 1:
        st["note"] = "K<1: excluded by Lemma B2 alone"
        return st
    cls = {'E': alpha, 'F': beta}

    def isp(y, ctx):
        # primality oracle; an unknown result is recorded as an open node, never silently dropped
        try:
            return is_prime_certain(y)
        except ArithmeticError:
            st["open"].append(("primality-unknown", y, ctx))
            return False

    def bounds(comps):
        lo = hi = Fr(1)
        for (lab, p, kind) in comps:
            if lab == 'S':
                v = lim(p); lo *= v; hi *= v
            elif kind[0] == 'x':
                v = rr(p, kind[1]); lo *= v; hi *= v
            else:
                lo *= rr(p, cls_exp(cls[lab], kind[1])); hi *= lim(p)
        return lo, hi

    def refine(comps):
        # split the big component with the smallest current exponent
        idx = min((j for j, c in enumerate(comps) if c[0] != 'S' and c[2][0] == 'b'),
                  key=lambda j: cls_exp(cls[comps[j][0]], comps[j][2][1]))
        lab, p, (_, i) = comps[idx]
        a = comps[:idx] + [(lab, p, ('x', cls_exp(cls[lab], i)))] + comps[idx + 1:]
        b = comps[:idx] + [(lab, p, ('b', i + 1))] + comps[idx + 1:]
        return a, b

    def kinds(lab):
        return [('x', cls_exp(cls[lab], i)) for i in range(NEXACT)] + [('b', NEXACT)]

    def go(comps, last, need, Ssum, depth_ref=0):
        st["nodes"] += 1
        if deadline and time.time() > deadline:
            raise TimeoutError
        m = need['E'] + need['F'] + need['S']
        lo, hi = bounds(comps)
        big = any(c[0] != 'S' and c[2][0] == 'b' for c in comps)
        if m == 0:
            if Ssum != K:
                return
            if not big:
                if lo == T:
                    st["sols"].append(comps)
                return
            if hi <= T or lo > T:
                return
            if depth_ref > MAXREF:
                st["open"].append(("refine-limit", comps)); return
            for c in refine(comps):
                go(c, last, need, Ssum, depth_ref + 1)
            return
        if lo >= T:
            return
        res = None
        if not big and need['E'] == 0 and need['F'] == 0 and lo < T:
            # Lemma B1: remaining factor U = T/lo must be an Euler ratio; its prime set is unique.
            U = T / lo
            # cheap necessary test (Lemma B1 proof): every prime factor of the numerator lies in S,
            # hence is > last (and >= pmin) and occurs to the first power only.
            Anum = U.numerator
            bad = False
            for l in SMALLP:
                if l > last:
                    break
                if Anum % l == 0:
                    bad = True
                    break
            if bad:
                st["b1_cut"] = st.get("b1_cut", 0) + 1
                return
            if need['S'] == 2:
                # Lemma B1-2 (factor-free decode of two Euler primes s1<s2): A | s1 s2, A > 1, and A is not
                # s1 alone (that would need s2 | s1-1).  So A = s1 s2 with B = (s1-1)(s2-1), or A = s2 with
                # s1 | s2-1 and B = (s1-1)(s2-1)/s1.
                A_, B_ = U.numerator, U.denominator
                cands = []
                # case A = s1 s2: s1 + s2 = A - B + 1, s1 s2 = A
                S1 = A_ - B_ + 1
                disc = S1 * S1 - 4 * A_
                if disc >= 0:
                    rt = isqrt(disc)
                    if rt * rt == disc and (S1 - rt) % 2 == 0:
                        cands.append(((S1 - rt) // 2, (S1 + rt) // 2))
                # case A = s2, s1 = (A-1)/(A-1-B)
                if A_ - 1 - B_ > 0 and (A_ - 1) % (A_ - 1 - B_) == 0:
                    cands.append(((A_ - 1) // (A_ - 1 - B_), A_))
                st["b1_2"] = st.get("b1_2", 0) + 1
                for (a1, a2) in cands:
                    if a1 < a2 and a1 > last and a1 >= pmin and Fr(a1, a1 - 1) * Fr(a2, a2 - 1) == U                             and isp(a1, comps) and isp(a2, comps)                             and Ssum + vp(a1 - 1, 2) + vp(a2 - 1, 2) == K:
                        st["sols"].append(comps + [('S', a1, None), ('S', a2, None)])
                return
            res = euler_decode((U.numerator, U.denominator), min_prime=last + 1)
            st["b1"] = st.get("b1", 0) + 1
            if res[0] == 'INCONCLUSIVE':
                st["b1_fallback"] = st.get("b1_fallback", 0) + 1
                res = None          # fall through to ordinary (complete) enumeration
            elif res[0] == 'NONE':
                return
        if not big and need['E'] == 0 and need['F'] == 0 and lo < T and res is not None:
            if res[0] == 'REP':
                Sx = res[1]
                if len(Sx) == need['S'] and min(Sx) >= max(last + 1, pmin) and \
                        Ssum + sum(vp(s - 1, 2) for s in Sx) == K:
                    st["sols"].append(comps + [('S', s, None) for s in Sx])
            return
        if hi >= T:
            if not big:
                return
            if hi == T:
                st["degenerate"] += 1
            if depth_ref > MAXREF:
                st["open"].append(("degenerate/refine-limit", comps)); return
            for c in refine(comps):
                go(c, last, need, Ssum, depth_ref + 1)
            return
        # hi < T : add components
        if m == 1:
            lab = [k for k in need if need[k]][0]
            tlo, thi = T / hi, T / lo     # needed last factor lies in [tlo, thi]
            # S last: s/(s-1) in [tlo,thi]  -> s in [1/(thi-1)+1, 1/(tlo-1)+1]
            # E/F last: r(y,e) in (1+1/(y+1), y/(y-1)) -> y > 1/thi-1 - 1, y < 1 + 1/(tlo-1)
            ylo = max(last + 1, int(1 / (thi - 1)) - 2)
            yhi = int(1 / (tlo - 1)) + 3
            if big and yhi - ylo > 50:
                if depth_ref > MAXREF:
                    st["open"].append(("m1-window", comps)); return
                for c in refine(comps):
                    go(c, last, need, Ssum, depth_ref + 1)
                return
            if yhi - ylo > 10 ** 7:
                st["open"].append(("m1-wide", comps, ylo, yhi)); return
            for y in range(ylo, yhi + 1):
                if y <= last or y < pmin or not isp(y, comps):
                    continue
                if lab == 'S':
                    ns = Ssum + vp(y - 1, 2)
                    if ns == K:
                        go(comps + [('S', y, None)], y, {'E': 0, 'F': 0, 'S': 0}, ns, depth_ref)
                else:
                    if not big:
                        t = T / lo
                        if not (lim(y) > t):
                            continue
                        i = 0
                        while rr(y, cls_exp(cls[lab], i)) < t:
                            i += 1
                        if rr(y, cls_exp(cls[lab], i)) == t and Ssum == K:
                            st["sols"].append(comps + [(lab, y, ('x', cls_exp(cls[lab], i)))])
                    else:
                        nd = {'E': 0, 'F': 0, 'S': 0}
                        for kd in kinds(lab):
                            go(comps + [(lab, y, kd)], y, nd, Ssum, depth_ref)
            return
        t = T / hi
        y = max(last + 1, pmin)
        # exact upper end of the window: largest x with (x/(x-1))^m > t
        a_, b_ = y, 2 * y
        while b_ ** m * t.denominator > t.numerator * (b_ - 1) ** m:
            b_ *= 2
        while b_ - a_ > 1:
            mid = (a_ + b_) // 2
            if mid ** m * t.denominator > t.numerator * (mid - 1) ** m:
                a_ = mid
            else:
                b_ = mid
        wk = (m, tuple(sorted(k for k in need if need[k])), big)
        st.setdefault("win", {})
        w0 = st["win"].get(wk, (0, 0, 0))
        st["win"][wk] = (w0[0] + 1, w0[1] + max(0, a_ - y), max(w0[2], a_ - y))
        # ---- Lemma SS2 (scale separation): remaining = two Euler primes, >=1 big component.
        if USE_LEMMAS and big and m == 2 and need['S'] == 2:
            C = Fr(1); epsmax = Fr(1)
            for (lab_, p_, kind_) in comps:
                if lab_ == 'S':
                    C *= lim(p_)
                elif kind_[0] == 'x':
                    C *= rr(p_, kind_[1])
                else:
                    e0 = cls_exp(cls[lab_], kind_[1])
                    C *= lim(p_)
                    epsmax *= 1 + Fr(p_ + 1, p_ ** (e0 + 1) - 1)
            epsmax -= 1
            V = T / C
            v1, v2 = V.numerator, V.denominator
            Mw = a_
            if epsmax * V * v2 * Mw < 1 and 2 * epsmax * V * v2 * v2 * Mw * Mw < 1:
                st["ss2"] = st.get("ss2", 0) + 1
                # every solution has s1/(s1-1) == V exactly
                if v1 - v2 == 1 and last < v1 <= Mw and v1 >= pmin:
                    ns = Ssum + vp(v1 - 1, 2)
                    if ns + 1 <= K and isp(v1, comps):
                        go(comps + [('S', v1, None)], v1, {'E': 0, 'F': 0, 'S': 1}, ns, depth_ref)
                return
            # SS2 not yet applicable: epsmax too large.  Refine the big component(s) instead of scanning
            # the window: exact children have only Euler primes left (Lemma B1 decodes them); big children
            # have smaller epsmax with V, v2, M unchanged, so SS2 applies after finitely many refinements.
            if a_ - y > SS2_REFINE_THRESHOLD and depth_ref <= MAXREF:
                st["ss2_refine"] = st.get("ss2_refine", 0) + 1
                for c in refine(comps):
                    go(c, last, need, Ssum, depth_ref + 1)
                return
        # ---- Lemma NM: remaining = one exact label (class exponent >= 4) + one Euler prime, no big.
        if USE_LEMMAS and not big and m == 2 and need['S'] == 1 and (need['E'] + need['F'] == 1):
            labx = 'E' if need['E'] else 'F'
            emin = cls_exp(cls[labx], 0)
            if emin >= 4:
                U = T / lo
                A_, B_ = U.numerator, U.denominator
                bound = 3 * A_ * B_
                # largest p with p^(emin-2) < bound
                lo_p, hi_p = 1, 2
                while hi_p ** (emin - 2) < bound:
                    hi_p *= 2
                while hi_p - lo_p > 1:
                    mid = (lo_p + hi_p) // 2
                    if mid ** (emin - 2) < bound:
                        lo_p = mid
                    else:
                        hi_p = mid
                Pmax = lo_p
                if Pmax - y <= WCAP:
                    st["nm"] = st.get("nm", 0) + 1
                    x = max(last + 1, pmin)
                    while x <= Pmax:
                        if deadline and time.time() > deadline:
                            raise TimeoutError
                        if x % 2 == 1 and isp(x, comps):
                            i = 0
                            while True:
                                e_ = cls_exp(cls[labx], i)
                                if x ** (e_ - 2) >= bound:
                                    break
                                W = U / rr(x, e_)
                                if W.numerator - W.denominator == 1:
                                    s_ = W.numerator
                                    if s_ > last and s_ != x and s_ >= pmin and isp(s_, comps) and                                             Ssum + vp(s_ - 1, 2) == K:
                                        st["sols"].append(comps + [(labx, x, ('x', e_)), ('S', s_, None)])
                                i += 1
                        x += 1
                    return
        if a_ - y > WCAP:
            st["open"].append(("wide-window", y, a_, dict(need), Ssum, comps)); return
        while True:
            if y ** m * t.denominator <= t.numerator * (y - 1) ** m:
                break
            if deadline and time.time() > deadline:
                raise TimeoutError
            if y % 2 == 1 and isp(y, comps):
                for lab in ('E', 'F', 'S'):
                    if not need[lab]:
                        continue
                    nd = dict(need); nd[lab] -= 1
                    if lab == 'S':
                        ns = Ssum + vp(y - 1, 2)
                        if ns + nd['S'] > K:
                            continue
                        go(comps + [('S', y, None)], y, nd, ns, depth_ref)
                    else:
                        for kd in kinds(lab):
                            go(comps + [(lab, y, kd)], y, nd, Ssum, depth_ref)
            y += 1

    t0 = time.time()
    st["t0"] = t0
    try:
        for nS in range(1, K + 1):
            go([], pmin - 1, {'E': 1, 'F': 1, 'S': nS}, 0)
    except TimeoutError as ex:
        ex.st = st
        raise
    st["time"] = time.time() - t0
    return st

if __name__ == "__main__":
    import json
    al, be = int(sys.argv[1]), int(sys.argv[2])
    T = Fr(int(sys.argv[3]), int(sys.argv[4])) if len(sys.argv) > 4 else Fr(100, 91)
    pmin = int(sys.argv[5]) if len(sys.argv) > 5 else 5
    TL = float(os.environ.get("TLIMIT", "3000"))
    out = os.environ.get("OPENOUT")
    timed_out = False
    try:
        st = run(al, be, T, pmin, time.time() + TL)
    except TimeoutError as ex:
        st = ex.st; timed_out = True
    if timed_out:
        v = "TIMEOUT (INCONCLUSIVE; partial: %d open so far)" % len(st["open"])
    else:
        v = "COMPLETE" if not st["open"] else "INCONCLUSIVE(%d open)" % len(st["open"])
    lem = {k: st[k] for k in ("ss2", "ss2_refine", "nm", "b1", "b1_2", "b1_cut", "b1_fallback") if k in st}
    print("T=%s alpha=%d beta=%d K=%d nodes=%d degenerate=%d sols=%s time=%.1fs %s lemmas=%s %s"
          % (T, al, be, st["K"], st["nodes"], st["degenerate"], st["sols"], st.get("time", TL), v, lem, st.get("note", "")))
    for o in st["open"][:3]:
        print("  open:", str(o)[:300])
    if out:
        json.dump({"T": str(T), "alpha": al, "beta": be, "K": st["K"], "verdict": v, "nodes": st["nodes"],
                   "sols": [str(x) for x in st["sols"]], "open": [str(o) for o in st["open"]]},
                  open(out, "w"), indent=0)
