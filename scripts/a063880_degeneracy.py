"""Partial degeneracies prod_{q in Q} r(q,f_q) = prod_{p in S} (1 + (p+1)/(p^{e+1}-1)), primes distinct.
Case |Q|=1: the last prime q solved exactly (r(q,.) near 1+1/q). """
from fractions import Fraction as F
from math import isqrt
import itertools, time
from sympy import isprime
sig=lambda x,e:(x**(e+1)-1)//(x-1)
r=lambda x,e:F(sig(x,e),1+x**e)
eta=lambda p,e:F(p+1,p**(e+1)-1)
def solve_q(t,excl):
    out=[]; u=1/(t-1)
    for q in range(max(3,int(u)-3), int(u)+4):
        if q in excl or q%2==0 or not isprime(q) or F(q,q-1)<=t: continue
        g=2
        while r(q,g)<t: g+=1
        if r(q,g)==t: out.append((q,g))
    return out
P=[p for p in range(3,200) if isprime(p)]
found=[]; t0=time.time()
for size in (1,2,3):
  if size==3: P=P[:15]
  for S in itertools.combinations(P,size):
    for es in itertools.product(range(2,13 if size==1 else (9 if size==2 else 6)),repeat=size):
      t=F(1)
      for p,e in zip(S,es): t*=1+eta(p,e)
      for q,g in solve_q(t,set(S)): found.append((S,es,q,g))
  print("|S|=%d done (%.0fs)"%(size,time.time()-t0),flush=True)
print("degeneracies with |Q|=1:",found)
