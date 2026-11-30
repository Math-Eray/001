"""Theorem: sigma(n) = 3*usigma(n) has no solution whose powerful part (core) has <= 3 prime factors.
Reduction (see progress report section 19): the core must be 2^a 3^b q^e (a,b,e >= 2, q >= 5 prime) and
   r(2,a) r(3,b) r(q,e) = 3   <=>   q is a root of  P(z) = D z^{e+1} - A z^e + A z - D,
   N = 2^{a+1}-1, M = 3^b, A = 3(N+3)(M+1), D = 4N+9M+9.
2-adic identity: e=2 forces b = 3 (mod 4); e=3 forces b even.
 e=2: P = (z-1)(D z^2 - (A-D) z + D): need Delta2 = (A-D)^2 - 4D^2 to be a square.
 e=3: P = (z-1)(z+1)(D z^2 - A z + D): need Delta3 = A^2 - 4D^2 a square; for a>=3, v2(Delta3)=7 (hand proof).
 e>=4: hand proof gives q < 200, e <= 7 (q>=7), a <= 20, b <= 12; checked directly (q=5 too, larger box).
This script runs: (1) direct check of the e=2,3 discriminants for a<400, b<260;
(2) congruence sieves covering all remaining (a,b); (3) the finite e>=4 box."""
from math import isqrt, gcd, lcm
from fractions import Fraction
from sympy import primerange, divisor_sigma
def ordm(g,m):
    if gcd(g,m)!=1: return 1
    k,x=1,g%m
    while x!=1: x=x*g%m; k+=1
    return k
def AD(a,b,m=None):
    if m is None: N=2**(a+1)-1; M=3**b
    else: N=pow(2,a+1,m)-1; M=pow(3,b,m)
    return 3*(N+3)*(M+1), 4*N+9*M+9
Delta={2:lambda A,D:(A-D)**2-4*D*D, 3:lambda A,D:A*A-4*D*D}
bok={2:lambda b:b%4==3, 3:lambda b:b%2==0}
# (1) direct
hits=[]
for a in range(2,400):
    for b in range(2,260):
        A,D=AD(a,b)
        for e in (2,3):
            if not bok[e](b): continue
            d=Delta[e](A,D)
            if d>=0 and isqrt(d)**2==d:
                # roots q of D q^2 - B q + D with B=A-D (e=2) or A (e=3)
                B=A-D if e==2 else A; s=isqrt(d)
                hits.append((e,a,b,[Fraction(B+t*s,2*D) for t in (1,-1)]))
print('(1) square discriminants for a<400,b<260:',hits)
# (2) sieves
def sieve(e,mods,AMIN,BMIN,fixA=None,fixB=None,cap=4_000_000):
    La,Lb=1,(1 if fixB is not None else 4); surv={(0,b0) for b0 in range(Lb)}
    for m in mods:
        S=set(x*x%m for x in range(m))
        La2=1 if fixA is not None else lcm(La,ordm(2,m))
        Lb2=1 if fixB is not None else lcm(lcm(Lb,ordm(3,m)),4)
        if (La2//La)*(Lb2//Lb)*len(surv)>cap: continue
        new=set()
        for (a0,b0) in surv:
            for i in range(La2//La):
                for j in range(Lb2//Lb):
                    A0=a0+i*La; B0=b0+j*Lb
                    a=fixA if fixA is not None else AMIN+((A0-AMIN)%La2)
                    b=fixB if fixB is not None else BMIN+((B0-BMIN)%Lb2)
                    if not bok[e](b): continue
                    A,D=AD(a,b,m)
                    if Delta[e](A,D)%m in S: new.add((A0,B0))
        surv=new; La,Lb=La2,Lb2
        if not surv: return 'killed (last modulus %d)'%m
    return 'NOT killed: %d classes'%len(surv)
P0=[16,27,5,7,13,19,37,73,17,41,11,31,61,109,241,181,433]
more=[3**5,3**7,3**9,2**8,2**10]+[p for p in primerange(23,3000) if p not in P0]
print('(2) e=2, a>=10, b>=9      :',sieve(2,P0+more,10,9))
for a in range(2,10):
    print('    e=2, a=%d, b>=9        :'%a,sieve(2,P0[1:]+more[:60],None,9,fixA=a))
L=2*2*2*3*3*5*7*11*13
msa=[2**12]+[p for p in primerange(5,20000) if L%ordm(2,p)==0]
print('    e=2, b=3, a>=12       :',sieve(2,msa,12,None,fixB=3))
print('    e=2, b=7, a>=10       :',sieve(2,P0+more[:60],10,None,fixB=7))
print('    e=3, a=2, b>=9        :',sieve(3,P0[1:]+more[:60],None,9,fixA=2))
def v2(x):
    c=0
    while x%2==0: x//=2; c+=1
    return c
print('    e=3, a>=3: v2(Delta3)=7 (hand proof); spot check:',
      all(v2(Delta[3](*AD(a,b)))==7 for a in range(3,40) for b in range(2,60,2)))
# (3) e>=4 finite box
def r(p,e): return Fraction(int(divisor_sigma(p**e)),1+p**e)
sols=[]
for q in primerange(5,200):
    for e in range(4,13):
        rq=r(q,e)
        for a in range(2,23):
            for b in range(2,15):
                if r(2,a)*r(3,b)*rq==3: sols.append((a,b,q,e))
print('(3) e>=4 box (q<200, e<=12, a<=22, b<=14) solutions:',sols)
