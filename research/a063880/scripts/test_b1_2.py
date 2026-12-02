# test closed-form two-Euler decode against brute force
import sys, os, random
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from fractions import Fraction as F
from math import isqrt
from a063880lib import primes_upto, euler_decode
ps=primes_upto(5000)[2:]; rng=random.Random(2)
def dec2(U):
    A,B=U.numerator,U.denominator; c=[]
    S1=A-B+1; d=S1*S1-4*A
    if d>=0:
        t=isqrt(d)
        if t*t==d and (S1-t)%2==0: c.append(((S1-t)//2,(S1+t)//2))
    if A-1-B>0 and (A-1)%(A-1-B)==0: c.append(((A-1)//(A-1-B),A))
    return [x for x in c if x[0]<x[1] and x[0]>1 and F(x[0],x[0]-1)*F(x[1],x[1]-1)==U]
n=0
for _ in range(20000):
    a,b=sorted(rng.sample(ps,2)); U=F(a,a-1)*F(b,b-1)
    assert (a,b) in dec2(U),(a,b); n+=1
# special: s1 | s2-1 cases
for a in ps[:50]:
    for b in ps:
        if b>a and (b-1)%a==0:
            U=F(a,a-1)*F(b,b-1); assert (a,b) in dec2(U); n+=1
print("two-Euler closed-form decode recovers",n,"planted pairs")
