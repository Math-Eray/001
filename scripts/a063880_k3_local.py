"""Local (p-adic) test for balanced k=3 even patterns: for each prime power m=p^k,
which classes of a (mod ord_m(2)) admit units u,v,w mod m with
   N*prod sigma(q^e) == (N+3)*prod(1+q^e)  (mod m),  N=2^{a+1}-1 ?
Then intersect over m (a is shared) via CRT on a mod lcm."""
import sys
from math import lcm
def sig(q,e,m): return sum(pow(q,i,m) for i in range(e+1))%m
def ordm(m):
    k,x=1,2%m
    while x!=1: x=x*2%m; k+=1
    return k
def allowed(es,m):
    o=ordm(m); units=[q for q in range(m) if q%2 and all(q%p for p in [3,5,7,11,13,17,19,23,29,31,37,41,43,47] if m%p==0)]
    units=[q for q in range(1,m) if __import__('math').gcd(q,m)==1]
    tab=[{} for _ in es]
    for j,e in enumerate(es):
        S=set()
        for q in units: S.add((sig(q,e,m),(1+pow(q,e,m))%m))
        tab[j]=S
    # combine products as pairs (A,B)
    prods={(1,1)}
    for S in tab:
        prods={(A*s%m,B*t%m) for (A,B) in prods for (s,t) in S}
    ok=[]
    for a in range(o):
        N=(pow(2,a+1,m)-1)%m
        if any((N*A-(N+3)*B)%m==0 for A,B in prods): ok.append(a)
    return o,ok
pats=[(2,3,3),(2,5,7),(3,3,4),(3,3,6),(3,5,5),(4,5,7),(4,7,9)]
mods=[3,9,27,5,25,7,49,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97]
for es in pats:
    L=1; A={0}
    for m in mods:
        o,ok=allowed(es,m)
        if len(ok)<o:
            L2=lcm(L,o); A={x for x in range(L2) if x%L in A and x%o in ok}; L=L2
    print(es,'a mod',L,':',len(A),'classes allowed','(fraction %.3f)'%(len(A)/L))
