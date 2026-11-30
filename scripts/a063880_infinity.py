"""Exact search for SOLUTIONS AT INFINITY of prod_F r(p,e) * prod_S p/(p-1) = TARGET (S nonempty),
distinct odd primes >= PMIN, exact exponents >= 2 for F.  This is the non-degeneracy needed for
Heath-Brown-type bounds (route 2a).  Components: exact (p,e), or 'large' (p, >=E) with r in [r(p,E), p/(p-1)];
a full leaf whose upper end equals TARGET exactly is a solution at infinity (large comps -> infinity).
A prefix whose upper end equals TARGET with primes still to add is also recorded (remaining primes -> infinity).
Usage: python3 a063880_infinity.py NUM DEN K PMIN SECONDS     (run on the user's machine, 2026-11-30)"""
import sys, time
from fractions import Fraction as F
from math import isqrt
def isprime(n): return n>1 and all(n%k for k in range(2,isqrt(n)+1))
sig=lambda x,e:(x**(e+1)-1)//(x-1)
def r(x,e): return F(sig(x,e),1+x**e)
lim=lambda x:F(x,x-1)
E0=5
def run(TARGET,k,PMIN,T):
    st={"nodes":0,"inf":[],"pref":[]}
    dl=time.time()+T
    def bounds(c):
        lo=hi=F(1)
        for p,e,big in c:
            if big: lo*=r(p,e); hi*=lim(p)
            else: v=r(p,e); lo*=v; hi*=v
        return lo,hi
    def refine(c):
        i=min((j for j,x in enumerate(c) if x[2]),key=lambda j:c[j][1]); p,e,_=c[i]
        return [c[:i]+[(p,e,False)]+c[i+1:], c[:i]+[(p,e+1,True)]+c[i+1:]]
    def go(c,last,m):
        st["nodes"]+=1
        if time.time()>dl: raise TimeoutError
        lo,hi=bounds(c); big=any(x[2] for x in c)
        if m==0:
            if not big: return
            if hi==TARGET: st["inf"].append([(p,'inf' if b else e) for p,e,b in c]); return
            if hi<TARGET or lo>TARGET: return
            for x in refine(c): go(x,last,0)
            return
        if lo>=TARGET: return
        if hi>=TARGET:
            if hi==TARGET and big: st["pref"].append([(p,'inf' if b else e) for p,e,b in c])
            if not big or (hi==TARGET and max(x[1] for x in c if x[2])>40): return
            for x in refine(c): go(x,last,m)
            return
        if m==1:
            tlo=TARGET/hi; thi=TARGET/lo
            ylo=max(last+2,int(1/(thi-1))-2); yhi=int(1/(tlo-1))+3
            if big and yhi-ylo>6:
                for x in refine(c): go(x,last,m)
                return
            y=ylo+(1-ylo%2)
            while y<=yhi:
                if y>last and isprime(y):
                    if not big and lim(y)*lo==TARGET: st["inf"].append([(p,e) for p,e,b in c]+[(y,'inf')])
                    for e in range(2,E0): go(c+[(y,e,False)],y,0)
                    go(c+[(y,E0,True)],y,0)
                y+=2
            return
        t=TARGET/hi; y=last+2
        while y**m*t.denominator > t.numerator*(y-1)**m:
            if isprime(y):
                for e in range(2,E0): go(c+[(y,e,False)],y,m-1)
                go(c+[(y,E0,True)],y,m-1)
            y+=2
    t0=time.time()
    try: go([],PMIN-2,k,); status="COMPLETE"
    except TimeoutError: status="TIMEOUT"
    return st,status,time.time()-t0
if __name__=="__main__":
    num,den,k,pmin,T=map(int,sys.argv[1:6])
    st,status,dt=run(F(num,den),k,pmin,T)
    print(f"target {num}/{den} k={k}: {status} nodes={st['nodes']} {dt:.1f}s  infinity-solutions={st['inf']}  prefix-degeneracies={st['pref']}")
