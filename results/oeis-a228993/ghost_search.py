#!/usr/bin/env python3
# Round 13: search for ghost fixed points f(ρ^σ)=ρ (ρ=T-1/T, T=s/t). Usage: python3 ghost_search.py 1200 (~5s)
from math import gcd
import sys, time
def cfr(n,d):
    a=[]
    while d: a.append(n//d); n,d=d,n%d
    return a
def conv(a):
    P=[a[0]];Q=[1];pm,qm=1,0
    for x in a[1:]:
        P.append(x*P[-1]+pm);Q.append(x*Q[-1]+qm);pm,qm=P[-2],Q[-2]
    return P,Q
def Nmat(P,Q):
    # N = prod_{i<m} [[p_i,q_i],[q_i,0]]
    a,b,c,d=1,0,0,1
    for p,q in zip(P[:-1],Q[:-1]):
        a,b,c,d=a*p+b*q, a*q, c*p+d*q, c*q
    return a,b,c,d
N=int(sys.argv[1]); t0=time.time()
cnt=sd=tc=both=0; ex=[]
for t in range(1,N+1):
    for s in range(int(3.302*t),int(4.243*t)+2):
        if gcd(s,t)!=1: continue
        num,den=s*s-t*t,s*t
        g=gcd(num,den); num//=g; den//=g
        if not (3*den<num<4*den): continue
        a_=cfr(num,den)
        for rep in (a_, a_[:-1]+[a_[-1]-1,1] if a_[-1]>1 else None):
            if rep is None or len(rep)<2: continue
            P,Q=conv(rep); A,B,C,D=Nmat(P,Q); cnt+=1
            u=(D%s==0); v=(C%t==0)
            sd+=u; tc+=v
            if u and v:
                both+=1
                val=C*s**3+(D-A)*s*s*t-(B+C)*s*t*t-D*t**3
                ex.append((s,t,rep,val==0))
print(f't<={N}: {cnt} candidates; s|d: {sd}, t|c: {tc}, both: {both}')
print('  examples where both hold (s, t, rep, cubic==0):', ex[:8])
print(f'  ({time.time()-t0:.0f}s)')
