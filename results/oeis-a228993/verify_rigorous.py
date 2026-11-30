#!/usr/bin/env python3
"""
引理 C 的严格计算机辅助证明（区间算术，mpmath.iv；离散部分用 Fraction 精确计算）。

目标：  对所有 x ∈ X = (3,4)\\Q，  f(f(x)) ∈ C_2° ，其中 C_2 = I(3,3,1) = [13/4, 23/7]。
       另外打印 f(X) 和 f²(X) 的严格外包络。

数学依据（PROOF.md 引理 0/A/B）：
  * 一个“块” P = (前缀 p = [a_0..a_k], 区间 J)：P 由前缀为 p、且所有 j>k 的收敛子 c_j 都落在 J 里的点组成。
    普通柱集：J = 闭柱集 I(p)；尾组（a_{k+1} ≥ M）：J = hull([p], [p, M])。
  * 对 P 中的无理点：T_{k+1} = c_{k+1} + 1/T_{k+2}，c_{k+1} ∈ J，所以 T_{k+1} 落在
    [lo,hi] 下映射 T ↦ [lo + 1/T_max, hi + 1/T_min] 的不变区间里。从 [lo, hi+1/lo] 出发迭代，每一步都是有效的外包络。
    于是 f(x) = G(c_0, …, c_k, T_{k+1})（关于 T 单调），用区间算术求值。
  * 对 P 中深度 > k 的有理点：T_{k+1} ∈ [lo, hi + 1/lo]（因为最后一层 T_m = c_m，没有尾巴）。
    深度恰好为 k 的有理点 [p] 本身（当 p 是规范表示时）作为特殊点单独处理，用精确的 f 计算。
  * “r ∉ f(X)” 的证明：把 X 细分成块，直到每一块的（无理点）包络都不含 r。

运行：python3 verify_rigorous.py      （全部通过时以退出码 0 结束）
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

def ivq(fr):  # Fraction 的严格区间包络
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
    """包住 T_{k+1} 的区间。lo, hi 为 Fraction。"""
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
        self.p, self.J, self.tail = p, J, tail   # tail: None 表示普通柱集，否则为 M
    def xrange(self):
        """x 的取值范围（闭区间，Fraction）"""
        if self.tail is None:
            q = self.p[:-1] + [self.p[-1] + 1]
            return hull_frac(cf_value(self.p), cf_value(q))
        return self.J
    def enclosure(self, rational=False):
        c = convergents(self.p)
        return G_box(c, tail_box(self.J[0], self.J[1], rational))
    def special(self):
        """深度恰为 k 的规范有理点 [p]（只属于普通柱集节点）"""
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
    # (3,4) = ∪_{a_1} I(3,a_1)；a_1 ≥ M 并成一组：x ∈ (3, 3+1/M]
    return Piece([3], None, None).children(M) if False else \
        [Piece([3, j], hull_frac(cf_value([3, j]), cf_value([3, j + 1])), None) for j in range(1, M)] + \
        [Piece([3], (Fr(3), cf_value([3, M])), M)]

def refine_tail(pc, M):
    """尾组 (p, a_{k+1}≥M) 细分：拆出 a_{k+1}=M..2M-1 这几个柱集，以及新的尾组 a_{k+1}≥2M。"""
    p = pc.p; out = []
    for j in range(pc.tail, 2 * pc.tail):
        q = p + [j]; out.append(Piece(q, hull_frac(cf_value(q), cf_value(p + [j + 1])), None))
    out.append(Piece(p, hull_frac(cf_value(p), cf_value(p + [2 * pc.tail])), 2 * pc.tail))
    return out

def split(pc, M):
    return refine_tail(pc, pc.tail) if pc.tail is not None else pc.children(M)

# ------------------------------------------------------------------ 步骤 1：f(X) 的严格外包络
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

# ------------------------------------------------------------------ r ∉ f(X) 的自动证明
def exclude(r, M=12, maxn=200000):
    R = ivq(r); stack = roots(M); n = 0
    while stack:
        pc = stack.pop(); n += 1
        if n > maxn: return False, n
        E = pc.enclosure()
        if E.b < R.a or E.a > R.b: continue
        stack.extend(split(pc, M))
    return True, n

# ------------------------------------------------------------------ 步骤 2：f(U1) ⊂ 目标（包含有理点）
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
check("步骤 1: f(X) 的严格外包络", True,
      f"{len(U1)} 段, hull [{iv.nstr(iv.mpf(U1[0][0]), 8)}, {iv.nstr(iv.mpf(U1[-1][1]), 8)}], {n1} 块")

good, n2, specials, hull2, why = cover_second(U1, target)
check("步骤 2: 对所有 y∈U1（包括有理数，特殊点除外），f(y) ∈ C_2°", good,
      f"{n2} 块; f² 包络 ⊂ [{iv.nstr(iv.mpf(hull2[0]), 8)}, {iv.nstr(iv.mpf(hull2[1]), 8)}] {why}")

# 特殊有理点：要么 f(s) ∈ C_2°，要么证明 s ∉ f(X)
bad = []
for s in sorted(set(specials)):
    v = f_exact(s)
    if target[0] < v < target[1]: continue
    ex, ne = exclude(s)
    print(f"     特殊点 {s}: f={float(v):.6f} ∉ C_2°，排除 s∉f(X): {'已证' if ex else '失败'} ({ne} 块)")
    if not ex: bad.append(s)
check(f"步骤 3: {len(set(specials))} 个特殊有理点全部处理完", not bad, "未处理: " + str(bad))


# ------------------------------------------------------------------ 步骤 4（引理 E 的部分结果）：小分母有理数不在 f(X) 中
# 引理 E-loc：尾组 (p, a_{k+1}≥M) 中的点 x 满足 f(x) ≠ f(ρ^σ)，ρ=[p]。当 ρ²+4 是有理数平方时 f(ρ^σ) 是有理数，
# 搜索会沿着这个尾组无限细分，此时用 E-loc 直接排除这个尾组。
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
    return i >= 0 and x <= B_[i] + 1e-12          # 只用于挑候选；不在包络里的有理数由步骤 1 严格排除
QMAX = 200
cands = [Fr(p, q) for q in range(1, QMAX + 1) for p in range(3 * q + 1, 4 * q) if gcd(p, q) == 1 and inU_fast(Fr(p, q))]
# 严格性：f(X) ⊂ U1（步骤 1），所以 U1 之外的有理数自动不在 f(X) 中；浮点挑选时两端各放宽 1e-12，避免漏掉端点附近的候选
fails = []; eloc = []
for r in cands:
    good_, n_, u_ = exclude_eloc(r)
    if not good_: fails.append(r)
    if u_: eloc.append(r)
check(f"步骤 4: f(X) 包络内 q≤{QMAX} 的 {len(cands)} 个有理数都不在 f(X) 中", not fails,
      f"用到 E-loc 的: {[str(x) for x in eloc]}；未排除: {fails}")
print(f"\n{'LEMMA C PROVED + E(q≤200) PROVED (computer-assisted)' if ok else 'LEMMA C NOT ESTABLISHED'}   ({time.time()-t0:.1f}s)")
sys.exit(0 if ok else 1)
