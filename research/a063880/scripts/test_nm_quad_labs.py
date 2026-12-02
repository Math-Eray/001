import random, sys, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from fractions import Fraction as F
from math import gcd
from a063880lib import primes_upto
s_=lambda x,e:(x**(e+1)-1)//(x-1); r=lambda x,e:F(s_(x,e),1+x**e)
ps=primes_upto(3000)[2:]; rng=random.Random(11)
# quadratic identities for e in {2,3}
for _ in range(5000):
    p,s=rng.sample(ps,2); e=rng.choice([2,3]); U=r(p,e)*F(s,s-1); A,B=U.numerator,U.denominator; D=A-B
    n1,d1=((p*p+p+1,p*p+1) if e==2 else (p*p+1,p*p-p+1))
    G=A*d1-B*n1; assert G>0 and (A*B)%G==0, (p,e,s)
    assert (D*p*p-(B if e==2 else A)*p+(D-G))==0
# L-abs on random F2-type identities: build U=T from components, check s* | (1+p^e)(1+q^f) when s* coprime to T
cnt=0
for _ in range(5000):
    p,q,*S=rng.sample(ps,2+rng.randint(1,3)); e,f=rng.randint(2,9),rng.randint(2,9)
    T=r(p,e)*r(q,f)
    for x in S: T*=F(x,x-1)
    sm=max(S)
    if (T.numerator*T.denominator)%sm: 
        assert ((1+p**e)*(1+q**f))%sm==0,(p,e,q,f,S); cnt+=1
print("quadratic identities OK (5000); L-abs applicable & OK on",cnt,"instances")
