#!/usr/bin/env python3
"""
路线 A1：用严格区间算术把链条件推到更深的层（计算机辅助，无条件）。

记 A_n = f^n(X)。我们构造一列有限个区间的并 S_n，使得 A_n ⊂ S_n：
  * S_1 = verify_rigorous.py 步骤 1 的 f(X) 外包络；
  * 由 S_n 得到 S_{n+1}：覆盖 S_n 中的**所有**实数（A_n 里可能含有理数，这一点由引理 E 是否成立决定，这里不假设）：
      - 块 P = (前缀 p，长度 k+1；区间 J)。P 中的无理点，以及深度 ≥ k+2 的有理点：
            T_{k+1} ∈ 不变区间[lo + 1/T_max, hi + 1/T_min]（下界里有 1/T_{k+2}，T_{k+2} ≥ lo）；
            f = G(c_0..c_k, T_{k+1})，用区间算术求值。
      - 深度恰为 k 或 k+1 的有理点（[p] 本身，以及 [p, j]）：逐个精确计算 f 的值，作为单点加入。
        若这样的单点落在主簇之外，就用 exclude_eloc 证明该有理数 ∉ f(X)（于是 ∉ A_n，n≥1），从而丢掉它。
        如果某个块里这样的有理数有无穷多个（S_n 在 [p] 附近聚集），就继续细分这个块。
  * 输出每一层 S_n 凸包的直径，以及凸包两端连分数的公共前缀长度 d_n
    （即 S_n ⊂ C_{d_n}，所以 A_n ⊂ C_{d_n}）。

结论形式：对所有 x ∈ X 和 n ≤ N，f^n(x) ∈ C_{d_n}，且 diam A_n ≤ diam S_n。

运行：python3 chain_rigorous.py [N=6]
"""
import sys, time, math
from fractions import Fraction as Fr
from mpmath import iv, mpf, mp

SRC = open(__file__.replace("chain_rigorous.py", "verify_rigorous.py")).read().split("ok = True")[0]
exec(SRC)          # 复用 Piece / enclosure / exclude 等定义（见 verify_rigorous.py）

def tail_box(lo, hi, rational):
    """覆盖 verify_rigorous.py 中迭代 40 次的版本：直接用不变区间的精确不动点。
    Ψ([a,b]) = [lo+1/b, hi+1/a] 从 [lo, hi+1/lo] 出发单调收缩，极限是 Ψ 的不动点：
    b* = (hi + sqrt(hi^2 + 4 hi/lo))/2，a* = lo + 1/b*。真实取值范围包含在每个迭代里，因而包含在 [a*, b*] 里。"""
    L_, H_ = ivq(lo), ivq(hi)
    if rational:
        return iv.mpf([L_.a, (H_ + 1 / L_).b])
    b = (H_ + iv.sqrt(H_ * H_ + 4 * H_ / L_)) / 2
    a = L_ + 1 / b
    return iv.mpf([a.a, b.b])

def exclude_eloc(r, maxn=200000):
    """r ∉ f(X) 的严格证明（与 verify_rigorous.py 步骤 4 相同，含引理 E-loc）"""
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

def frac_le(fr, x):   # Fraction ≤ mpf x（严格比较：用区间）
    return ivq(fr).b <= x

def in_set(r, S):
    R = ivq(r)
    return any(not (R.b < a or R.a > b) for a, b in S)

def meets_set(xr, S):
    lo, hi = ivq(xr[0]).a, ivq(xr[1]).b
    return any(not (hi < a or lo > b) for a, b in S)

def boundary_rationals_in(p, jmin, S, JCAP=10**7):
    """[p, j] (j ≥ jmin) 中落在 S 里的那些；若 S 含 [p] 附近任意小的邻域（无穷多个），返回 None"""
    c = convergents(p); P_, Q_ = c[-1].numerator, c[-1].denominator
    P0, Q0 = (c[-2].numerator, c[-2].denominator) if len(c) >= 2 else (1, 0)
    rho = Fr(P_, Q_)
    if in_set(rho, S):   # S 包含 [p] 本身 → 附近的 [p,j] 有无穷多个落在 S 中（保守判断）
        return None
    out = []
    # 直接枚举：j 从 jmin 开始，值单调趋向 rho；一旦越过 S 的所有区间且远离，就停
    j = jmin; misses = 0
    while j < JCAP:
        v = Fr(P_ * j + P0, Q_ * j + Q0)
        if in_set(v, S): out.append(v); misses = 0
        else: misses += 1
        if misses > 64:
            # 跳跃式检查：距离 rho 的值以 ~1/j 收敛；用倍增步长检查是否还会再落入 S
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
    return k - 1, A[:k]          # 深度 d：共享 a_0..a_d

def enclosure_deep(pc):
    """P 中无理点以及深度 ≥ k+2 的有理点：T_{k+2} ∈ [lo, hi+1/lo]，所以 T_{k+1} ∈ [lo + 1/(hi+1/lo), hi + 1/lo]"""
    L_, H_ = ivq(pc.J[0]), ivq(pc.J[1])
    T = iv.mpf([(L_ + 1 / (H_ + 1 / L_)).a, (H_ + 1 / L_).b])
    return G_box(convergents(pc.p), T)

def split_geo(pc, M):
    """几何细分：尾组 a_{k+1} ≥ M 分成 [M,2M) 一段 + a ≥ 2M；一段 [M,M2) 二分，直到单个偏商。
    段的 J = hull([p,M],[p,M2])，包含 a_{k+1}∈[M,M2) 的点的所有 c_j (j>k)。"""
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
        if PROGRESS and n % 100 == 0: print(f"   … {n} 块, 栈 {len(stack)}, 前缀长 {len(pc.p)}, tail={pc.tail if not isinstance(pc.tail,int) or pc.tail<10**6 else '2^%d'%pc.tail.bit_length()}, 末项 {pc.p[-3:]}, {time.time()-T0:.0f}s", flush=True)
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
    # 引理 C（对所有点成立，包括有理点）：A_2 ⊂ [3.27465, 3.28324]；用其中的精确有理端点
    S = [(ivq(Fr(465, 142)).a, ivq(Fr(2643, 805)).b)]     # 465/142 = 3+1/(10/3+4/13)，2643/805 = 3+1/(13/4+16/57)
    excluded = set(); report = []
    hull = S[0]
    d, pre = common_prefix_depth(lo_(hull[0]), hi_(hull[1]), 60)
    print(f"n=2: S = [465/142, 2643/805]（引理 C）, 公共深度 d={d}", flush=True)
    for n in range(2, N):
        mp.dps = iv.dps
        diam = hi_(hull[1]) - lo_(hull[0])
        # 以引理 A 预测的下一层直径 ε_d 为尺度来设精度：tol = 1e-3·ε_d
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
        # 严格检查：S 的凸包落在闭柱集 I(pre) 内（端点用精确分数）
        e1 = cf_value(pre); e2 = cf_value(pre[:-1] + [pre[-1] + 1]); clo, chi = min(e1, e2), max(e1, e2)
        assert ivq(clo).b <= hull[0] and hull[1] <= ivq(chi).a, "凸包不在所声称的柱集内"
        print(f"n={n+1}: diam S ≤ {iv.nstr(iv.mpf(hull[1]-hull[0]),3)}, 公共深度 d={d}, 段数 {len(S)}, 块 {npcs}, "
              f"有理单点 {len(points)}（排除 {len(drop)}, 未排除且在主簇外 {len(fail)}）, {time.time()-t0:.0f}s", flush=True)
        report.append((n + 1, hull[1] - hull[0], d, fail))
        if fail:
            print("   未能排除的有理点:", [str(x) for x in fail[:5]]); break
    return report

PROGRESS = False
RATIONALS = False   # False：只跟踪“前 n-1 次迭代都是无理数”的轨道（不依赖引理 E）
if __name__ == "__main__":
    N = int(sys.argv[1]) if len(sys.argv) > 1 else 8
    rep = main(N)
    ds = [r[2] for r in rep]
    print("\nA1 结论（计算机辅助，严格）：对所有 x∈X，只要 f(x),…,f^{n-1}(x) 都是无理数，就有 f^n(x) ∈ C_{d_n}；"
          "并且任意两条这样的轨道满足 |f^n(x)-f^n(y)| ≤ diam S_n。")
    for r in rep:
        print(f"   n={r[0]}: d_n={r[2]}, diam S_n ≤ {mp.nstr(hi_(r[1]) if hasattr(r[1], '_mpi_') else r[1], 3)}")
