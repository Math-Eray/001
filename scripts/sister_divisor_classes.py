"""Route 5 check: for n <= X, the 2-adic valuations of sigma(n)/sigma**(n) (bi-unitary) and
sigma(n)/sigma_inf(n) (infinitary) are never positive, and neither ratio is an integer >= 2."""
from sympy import factorint
import sys
def v2(x):
    c=0
    while x%2==0: x//=2; c+=1
    return c
def sig(p,e): return (p**(e+1)-1)//(p-1)
def sbu(p,e): return sig(p,e) if e%2 else sig(p,e)-p**(e//2)
def sinf(p,e):
    r=1;i=0
    while e:
        if e&1: r*=1+p**(2**i)
        e>>=1;i+=1
    return r
X=int(float(sys.argv[1])) if len(sys.argv)>1 else 10**6
bad=[0,0]; ints=[{},{}]
for n in range(2,X+1):
    S=B=I=1
    for p,e in factorint(n).items(): S*=sig(p,e);B*=sbu(p,e);I*=sinf(p,e)
    for j,D in enumerate((B,I)):
        if v2(S)>v2(D): bad[j]+=1
        if S%D==0 and S//D>=2: ints[j].setdefault(S//D,[]).append(n)
print('n<=%d positive-v2 cases (biunitary, infinitary):'%X,bad,' integer ratios >=2:',ints)
