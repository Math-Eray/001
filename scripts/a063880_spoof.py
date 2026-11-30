"""Spoof search for A063880: replace primes by arbitrary odd integers >= 3 (see docs/A063880-literature.md section 8)."""
from fractions import Fraction as F
import itertools, time
sig=lambda x,e:(x**(e+1)-1)//(x-1)
r=lambda x,e:F(sig(x,e),1+x**e)
def find_last(t,g,lo):
    # find odd z>=lo with r(z,g)==t ; r decreasing in z
    if r(lo,g)<t: return None
    a,b=lo,lo
    while r(b,g)>t: b=2*b+1
    while b-a>2:
        m=(a+b)//2
        if r(m,g)>t: a=m
        else: b=m
    for z in range(max(lo,a-3),b+4):
        if z%2==1 and r(z,g)==t: return z
    return None
EX=range(2,9); B=200
sols=[]; t0=time.time()
# odd spoofs: k=3 and k=4 bases x<y<(z) odd >=3 (composite allowed), last base solved exactly
for k in (3,4):
  for xs in itertools.combinations(range(3,B if k==3 else 60,2),k-1):
    for es in itertools.product(EX,repeat=k-1):
      P=1
      for x,e in zip(xs,es): P*=r(x,e)
      t=F(2)/P
      if t<=1: continue
      for g in EX:
        z=find_last(t,g,xs[-1]+2)
        if z: sols.append(("odd",tuple(zip(xs,es))+((z,g),)))
  print("k=%d done, %.1fs"%(k,time.time()-t0), flush=True)
print("odd spoofs:",sols[:10], len(sols))
ev=[]
for a in range(2,13):
  N=2**(a+1)-1; T=F(N+3,N)
  for k in (1,2,3):
    rng=range(3,400,2) if k<=2 else range(3,80,2)
    for xs in itertools.combinations(rng,k-1) if k>1 else [()]:
      for es in itertools.product(EX,repeat=k-1):
        P=F(1)
        for x,e in zip(xs,es): P*=r(x,e)
        t=T/P
        if t<=1: continue
        for g in EX:
          z=find_last(t,g,(xs[-1]+2) if xs else 3)
          if z: ev.append((a,tuple(zip(xs,es))+((z,g),)))
print("even spoofs (a<=12):",ev)
