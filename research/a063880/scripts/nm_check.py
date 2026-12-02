import random, sys, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from fractions import Fraction as F
from a063880lib import primes_upto
s_=lambda x,e:(x**(e+1)-1)//(x-1); r=lambda x,e:F(s_(x,e),1+x**e)
ps=primes_upto(2000)[2:]
rng=random.Random(3); worst=0; n=0
for _ in range(20000):
    p,s=rng.sample(ps,2); e=rng.randint(2,12)
    U=r(p,e)*F(s,s-1)
    A,B=U.numerator,U.denominator
    assert p**(e-2) < 3*A*B, (p,e,s)
    worst=max(worst,p**(e-2)/(3*A*B)); n+=1
print("NM: p^(e-2) < 3AB holds on",n,"random (p,e,s); max p^(e-2)/(3AB) =",worst)
