# Spoof search for sigma = 2*usigma:  prod_i r~(x_i,a_i) = 2,
# r~(x,a) = (1+x+...+x^a)/(1+x^a), bases integers |x|>=2 (composite or negative allowed),
# exponents a>=2 (a=1 gives ratio 1).  Bases pairwise coprime (strongest spoof: only primality fails).
import sys, itertools
from fractions import Fraction
from math import gcd
B=int(sys.argv[1]); A=int(sys.argv[2]); COP=(len(sys.argv)<4)
def isprime(n):
    if n<2: return False
    i=2
    while i*i<=n:
        if n%i==0: return False
        i+=1
    return True
singles=[]
for x in range(-B,B+1):
    if abs(x)<2: continue
    for a in range(2,A+1):
        num=sum(x**i for i in range(a+1)); den=1+x**a
        if den==0 or num==0: continue
        singles.append(((x,a),Fraction(num,den)))
print('singles',len(singles))
def ok(fs):
    xs=[abs(f[0]) for f in fs]
    for i in range(len(xs)):
        for j in range(i+1,len(xs)):
            if (COP and gcd(xs[i],xs[j])!=1) or xs[i]==xs[j] and fs[i][0]==fs[j][0]: return False
    return True
def genuine(fs): return all(f[0]>0 and isprime(f[0]) for f in fs)
found=set()
two=Fraction(2)
byval={}
for f,v in singles: byval.setdefault(v,[]).append(f)
# k=1,2
for f,v in singles:
    if v==two: found.add((f,))
pairs={}
for i in range(len(singles)):
    f,v=singles[i]
    for j in range(i+1,len(singles)):
        g,w=singles[j]
        if COP and gcd(abs(f[0]),abs(g[0]))!=1: continue
        if f[0]==g[0]: continue
        p=v*w
        if p==two: found.add(tuple(sorted((f,g))))
        pairs.setdefault(p,[]).append((f,g))
print('pairs',sum(len(l) for l in pairs.values()))
# k=3: single * pair
for f,v in singles:
    for pr in pairs.get(two/v,[]):
        fs=tuple(sorted((f,)+pr))
        if len({t[0] for t in fs})==3 and ok(fs): found.add(fs)
# k=4: pair * pair
for p,lst in pairs.items():
    q=two/p
    if q not in pairs or p>q: continue
    for pr in lst:
        for qr in pairs[q]:
            fs=tuple(sorted(pr+qr))
            if len({t[0] for t in fs})==4 and ok(fs): found.add(fs)
res=[fs for fs in found if not genuine(fs)]
gen=[fs for fs in found if genuine(fs)]
print('genuine:',sorted(gen))
print('spoofs found:',len(res))
def kind(fs): return 'pos-composite-only' if all(f[0]>0 for f in fs) else 'has-negative'
for fs in sorted(res,key=lambda t:(len(t),kind(t),t))[:60]: print(len(fs),kind(fs),fs)
print('positive-only spoofs:',[fs for fs in res if all(f[0]>0 for f in fs)][:20])
rv={f:v for f,v in singles}
def primitive(fs):
    for k in range(1,len(fs)):
        for sub in itertools.combinations(fs,k):
            p=Fraction(1)
            for f in sub: p*=rv[f]
            if p==1 or p==2: return False
    return True
prim=[fs for fs in res if primitive(fs)]
print('PRIMITIVE spoofs:',len(prim))
for fs in sorted(prim,key=lambda t:(len(t),t))[:40]: print(' ',fs)
