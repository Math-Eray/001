# Positive bases only (composite, non-coprime allowed, distinct bases), meet-in-the-middle, product = 2.
import sys, itertools
from fractions import Fraction
X=int(sys.argv[1]); A=int(sys.argv[2]); K=int(sys.argv[3])
S=[((x,a),Fraction(x**(a+1)-1,(x-1)*(1+x**a))) for x in range(2,X+1) for a in range(2,A+1)]
two=Fraction(2)
def combos(m):
    D={}
    for c in itertools.combinations(range(len(S)),m):
        xs=[S[i][0][0] for i in c]
        if len(set(xs))<m or any(__import__("math").gcd(u,v)!=1 for u,v in itertools.combinations(xs,2)): continue
        p=Fraction(1)
        for i in c: p*=S[i][1]
        if p<2: D.setdefault(p,[]).append(c)
        elif p==2: sols.add(c)
    return D
sols=set()
D1=combos(1); D2=combos(2) if K>=2 else {}
D3=combos(3) if K>=5 else {}
def join(Da,Db):
    for p,la in Da.items():
        lb=Db.get(two/p)
        if not lb: continue
        for a in la:
            for b in lb:
                c=tuple(sorted(set(a)|set(b)))
                if len(c)==len(a)+len(b) and all(__import__("math").gcd(S[i][0][0],S[j][0][0])==1 for i,j in itertools.combinations(c,2)): sols.add(c)
join(D1,D2)                    # k=3
if K>=4: join(D2,D2)           # k=4
if K>=5: join(D2,D3)           # k=5
if K>=6: join(D3,D3)           # k=6
out=sorted({tuple(S[i][0] for i in c) for c in sols})
print('X=%d A=%d K<=%d'%(X,A,K),'solutions:',out)
