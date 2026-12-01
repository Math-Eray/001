"""Route 6: F_2[x] analogue. Search non-squarefree A with sigma(A) = sigma*(A), where
sigma(P^e)=1+P+...+P^e and sigma*(P^e)=1+P^e (P irreducible). Polynomials are int bitmasks.
Usage: python3 poly_F2_sigma_usigma.py MAXDEG MAXEXP MAXCOMPONENTS"""
import itertools, sys
def mul(a,b):
    r=0
    while b:
        if b&1: r^=a
        a<<=1; b>>=1
    return r
def deg(a): return a.bit_length()-1
def mod(a,b):
    db=deg(b)
    while a and deg(a)>=db: a^=b<<(deg(a)-db)
    return a
def irreducibles(maxd):
    out=[]
    for d in range(1,maxd+1):
        for p in range(1<<d,1<<(d+1)):
            if all(mod(p,q)!=0 for q in out if 2*deg(q)<=d): out.append(p)
    return out
def pw(a,e):
    r=1
    for _ in range(e): r=mul(r,a)
    return r
def sig(P,e):
    s=0;t=1
    for _ in range(e+1): s^=t; t=mul(t,P)
    return s
D,E,K=map(int,sys.argv[1:4])
irr=irreducibles(D)
comp=[(P,e,sig(P,e),1^pw(P,e)) for P in irr for e in range(2,E+1)]
sols=[]
for k in range(1,K+1):
    for c in itertools.combinations(comp,k):
        if len({t[0] for t in c})<k: continue
        L=R=1
        for _,_,s,u in c: L=mul(L,s); R=mul(R,u)
        if L==R: sols.append([(bin(P)[2:],e) for P,e,_,_ in c])
print('deg<=%d (%d irreducibles), exps 2..%d, <=%d components: %d solutions'%(D,len(irr),E,K,len(sols)), sols[:20])
