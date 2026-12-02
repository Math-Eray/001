# Usage: python3 -I scripts/a063880_rigorous_odd.py K SECONDS
"""Rigorous search: no odd core with k primes, ANY exponents >= 2 (prod r(p,e) = 2).
Components: exact (p,e) or large (p, >=E) with r in [r(p,E), p/(p-1)).  Exact rationals throughout."""
import sys, time
from fractions import Fraction as F
from math import isqrt
def isprime(n): return n>1 and all(n%k for k in range(2,isqrt(n)+1))
sig=lambda x,e:(x**(e+1)-1)//(x-1)
def r(x,e): return F(sig(x,e),1+x**e)
lim=lambda x:F(x,x-1)
E0=5   # exponents 2..E0-1 exact, then large class >=E0
import os
TARGET=F(int(os.environ.get("TN","2")),int(os.environ.get("TD","1")))
stats={"nodes":0,"degenerate":[],"sols":[]}
def bounds(comps):
    lo=hi=F(1)
    for (p,e,big) in comps:
        if big: lo*=r(p,e); hi*=lim(p)
        else: v=r(p,e); lo*=v; hi*=v
    return lo,hi
def refine(comps):
    # split the large component with smallest E
    i=min((j for j,c in enumerate(comps) if c[2]), key=lambda j:comps[j][1])
    p,e,_=comps[i]
    a=comps[:i]+[(p,e,False)]+comps[i+1:]
    b=comps[:i]+[(p,e+1,True)]+comps[i+1:]
    return a,b
def go(comps,last,m,deadline):
    stats["nodes"]+=1
    if time.time()>deadline: raise TimeoutError
    lo,hi=bounds(comps); big=any(c[2] for c in comps)
    if m==0:
        if not big:
            if lo==TARGET: stats["sols"].append(comps)
            return
        if hi<=TARGET or lo>TARGET: return
        for c in refine(comps): go(c,last,0,deadline)
        return
    if lo>=TARGET: return
    if hi>=TARGET:
        if not big: return
        if hi==TARGET:
            # degenerate: refine once more is useless; record and refine anyway with a cap
            if len(stats["degenerate"])<20: stats["degenerate"].append(comps)
            if max(c[1] for c in comps if c[2])>40: return
        for c in refine(comps): go(c,last,m,deadline)
        return
    if m==1:
        tlo=TARGET/hi; thi=TARGET/lo          # needed ratio of the last component lies in [tlo, thi]
        ylo=max(last+2, int(1/(thi-1))-2)     # r(y,2) <= thi  =>  y >= 1/(thi-1) - 1
        yhi=int(1/(tlo-1))+3                  # y/(y-1) > tlo  =>  y < 1 + 1/(tlo-1)
        if big and yhi-ylo>6:
            for c in refine(comps): go(c,last,m,deadline)
            return
        if not big:
            t=TARGET/lo
            y=ylo+(1-ylo%2)
            while y<=yhi:
                if y>last and isprime(y) and lim(y)>t:
                    g=2
                    while r(y,g)<t: g+=1
                    if r(y,g)==t: stats["sols"].append(comps+[(y,g,False)])
                y+=2
            return
        y=ylo+(1-ylo%2)
        while y<=yhi:
            if y>last and isprime(y):
                for e in range(2,E0): go(comps+[(y,e,False)],y,0,deadline)
                go(comps+[(y,E0,True)],y,0,deadline)
            y+=2
        return
    t=TARGET/hi                      # remaining product must exceed t (>1)
    y=last+2
    while True:
        if y**m*t.denominator <= t.numerator*(y-1)**m: break   # (y/(y-1))^m <= t
        if isprime(y):
            for e in range(2,E0): go(comps+[(y,e,False)],y,m-1,deadline)
            go(comps+[(y,E0,True)],y,m-1,deadline)
        y+=2
if __name__=="__main__":
    k=int(sys.argv[1]); T=float(sys.argv[2])
    t0=time.time()
    try:
        go([],int(os.environ.get("LAST","1")),k,time.time()+T)
        print("k=%d: solutions=%s degenerate=%d nodes=%d  (%.1fs) COMPLETE"%(k,stats["sols"],len(stats["degenerate"]),stats["nodes"],time.time()-t0))
        if stats["degenerate"]: print("degenerate examples:",stats["degenerate"][:3])
    except TimeoutError:
        print("k=%d TIMEOUT nodes=%d"%(k,stats["nodes"]))
