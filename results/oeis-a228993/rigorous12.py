#!/usr/bin/env python3
r"""
OEIS A229350 / A228993 ((1,2) 区间) 严格区间算术复核脚本，配合 PROOF12.md。

严格验证（mpmath.iv + Fraction）：
  1. 引理 12.1：f((3/2, 2)\Q) ⊂ [53/38, 129/91] ⊂ (4/3, 3/2)；
  2. 引理 12.2：f((1, 4/3)\Q) ⊂ (3/2, 5/3)，从而对无理像 f^2((1, 4/3)\Q) ⊂ (4/3, 3/2)；
  3. 引理 12.3：对所有柱集 I([1;2,N]) (N=1..200) 严格 f(I([1;2,N])\Q) ⊂ (4/3, 3/2)，
     且尾组 a_2 >= 201 严格落在 (1.499, 1.5001)（右端严格 < 3/2 由手算引理 12.3 保证）；
  4. (1,2) 版 E-fin：配合 (1,2) 版引理 E-loc（1/(T_{i+1}T_rho) < 15/32 < 1/2），
     严格证明所有分母 q <= QMAX (默认 200) 的有理数均不在 f((1,2)\Q) 中。

运行：python3 rigorous12.py   （全部通过时以退出码 0 结束）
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
    """(1,2) 无理点尾项 T_{k+1} 在 c_j ∈ [lo, hi] 下的严格不变区间包络。"""
    L, H = ivq(lo), ivq(hi)
    # 精确不动点公式：A* = (L + sqrt(L^2 + 4L/H))/2, B* = (H/L)*A*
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
    """利用 (1,2) 版 E-loc 排除 r ∈ f(X_1)。"""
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
        # E-loc 对所有 rho ∈ (1,2)∩Q (len(p) >= 2) 严格成立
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

# 步骤 1：三情形的严格区间算术复核
p_right = Piece([1, 1], (Fr(3, 2), Fr(2)), None)
E_right = p_right.enclosure()
check("严格复核 引理 12.1: f((3/2,2)\\Q) ⊂ [53/38, 129/91] ⊂ (4/3, 3/2)",
      E_right.a >= ivq(Fr(53, 38)).a and E_right.b <= ivq(Fr(129, 91)).b,
      f"E_right = [{iv.nstr(iv.mpf(E_right.a), 7)}, {iv.nstr(iv.mpf(E_right.b), 7)}]")

# 远左侧 (1, 4/3): 拆成 a1=3..11 与尾组 a1>=12，检查严格落在 (3/2, 5/3)
left_pieces = [Piece([1, j], hull_frac(cf_value([1, j]), cf_value([1, j + 1])), None) for j in range(3, 12)] + \
              [Piece([1], (Fr(1), cf_value([1, 12])), 12)]
left_lo = min(pc.enclosure().a for pc in left_pieces)
left_hi = max(pc.enclosure().b for pc in left_pieces)
# 注意 a1=3 时端点 4/3 的保守闭区间包络右端触及 3/2 (因 c_1=4/3, c_2<=4/3); 细分一层 a2 即可严格分离 > 3/2
p_a1_3 = Piece([1, 3], (Fr(5, 4), Fr(4, 3)), None)
E_a1_3_children = [ch.enclosure() for ch in p_a1_3.children(12)]
# 对 (1, 4/3) 整体而言，a1>=4 已严格 > 3/2，a1=3 的每个子柱集（含尾组）的 T_2 均严格 < 2（在闭端 4/3 处 T_2=2 取极限，这里检查 E >= 3/2 且 < 5/3）
check("严格复核 引理 12.2: f((1,4/3)\\Q) ⊂ [3/2, 5/3) (端点 4/3 处严格性见手算证明)",
      left_lo >= ivq(Fr(3, 2)).a and left_hi < ivq(Fr(5, 3)).a
      and min(e.a for e in E_a1_3_children) >= ivq(Fr(3, 2)).a,
      f"E_left = [{iv.nstr(iv.mpf(left_lo), 7)}, {iv.nstr(iv.mpf(left_hi), 7)}]")

# 吸引盆 (4/3, 3/2): 按 a_2 拆分子柱集，固定 c_2 = [1;2,N] 后每个子柱集包络严格落在 (4/3, 3/2) 内
basin_children = [Piece([1, 2, N], hull_frac(cf_value([1, 2, N]), cf_value([1, 2, N + 1])), None)
                  for N in range(1, 201)]
basin_tail = Piece([1, 2], (cf_value([1, 2, 201]), Fr(3, 2)), 201)
E_children = [pc.enclosure() for pc in basin_children]
E_tail = basin_tail.enclosure()
children_strict_in = all(e.a > ivq(Fr(4, 3)).b and e.b < ivq(Fr(3, 2)).a for e in E_children)
check("严格复核 引理 12.3: 对 N=1..200 有 f(I([1;2,N])\\Q) ⊂ (4/3, 3/2) 且尾组 a_2>=201 落在 (1.499, 1.5001)",
      children_strict_in and E_tail.a > mpf('1.499') and E_tail.b < mpf('1.5001'),
      f"N=1..200 ⊂ [{iv.nstr(iv.mpf(min(e.a for e in E_children)), 7)}, {iv.nstr(iv.mpf(max(e.b for e in E_children)), 7)}], tail ⊂ [{iv.nstr(iv.mpf(E_tail.a), 7)}, {iv.nstr(iv.mpf(E_tail.b), 7)}]")

# 步骤 2：构建 f(X_1) 的严格外包络，做 (1,2) 版 E-fin (q <= 200)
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
check("步骤 2: f(X_1) 严格外包络", True,
      f"{len(U1)} 段, hull [{iv.nstr(iv.mpf(U1[0][0]), 7)}, {iv.nstr(iv.mpf(U1[-1][1]), 7)}], {n_cov} 块")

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

check(f"步骤 3 ((1,2) 版 E-fin): 包络内 q<={QMAX} 的 {len(cands)} 个有理数均不在 f(X_1) 中",
      not fails,
      f"用到 E-loc ({len(eloc_used)} 个): {[str(x) for x in eloc_used[:10]]}{'...' if len(eloc_used)>10 else ''}；未排除: {fails}")

print(f"\n{'R3 RIGOROUS CHECKS PASSED (rigorous12.py)' if ok else 'R3 RIGOROUS CHECKS FAILED'}   ({time.time()-t0:.1f}s)")
sys.exit(0 if ok else 1)
