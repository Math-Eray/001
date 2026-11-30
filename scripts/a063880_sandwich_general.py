"""Generalized sandwich lemma check: r(P^e) r(R^f) = 1 + c/M (docs/A063880.md)."""
from fractions import Fraction as F
from math import isqrt
sig=lambda p,e:(p**(e+1)-1)//(p-1)
isprime=lambda n:n>1 and all(n%k for k in range(2,isqrt(n)+1))
P_=[p for p in range(3,200) if isprime(p)]
def rho(R,f): return F(R*R-1,R**f-R) if f>=3 else F(1,R)
sols=[];bad=0;tested=0
for c in range(1,61):
  for P in P_:
    for e in range(2,8):
      if P**e>10**9: break
      for R in P_:
        if R==P: continue
        for f in range(2,8):
          if R**f>10**9: break
          U=1+P**e;V=1+R**f;S=sig(P,e)*sig(R,f)
          if S<=U*V or (c*U*V)%(S-U*V): continue
          M=c*U*V//(S-U*V); sols.append((c,P,e,R,f,M))
          d=c*(P-1)-M
          if e>=3 and d>=1:
            al=sig(P,e)-U; D=c*U-M*al; X=F((M+c)*(P+1)*M,D)
            val=X+d*rho(R,f); tested+=1
            if val.denominator!=1 or val<1: bad+=1
print("solutions found:",len(sols),"lemma-tested:",tested,"violations:",bad)
print("c with solutions:",sorted({s[0] for s in sols})[:40])
print("sample:",sols[:12])
print("small-c check: any solution with c<=7 ?", [s for s in sols if s[0]<=7])
for (c,P,e,R,f,M) in sols:
  d=c*(P-1)-M
  if e>=3 and d>=1:
    U=1+P**e;al=sig(P,e)-U;D=c*U-M*al;X=F((M+c)*(P+1)*M,D)
    print((c,P,e,R,f,M),"delta",d,"X=%.3f"%float(X),"delta*rho=%.3f"%float(d*rho(R,f)))
