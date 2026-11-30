"""Exact survey of all powerful numbers n <= X.
R(n) = sigma(n)/usigma(n) = prod_{p^e || n} sigma(p^e)/(1+p^e)  (for powerful n, all e >= 2).
Prints every integer value c >= 2 of R(n) with the cores attaining it.
Since R(p) = 1 for exponent 1, every solution of sigma(m) = c*usigma(m) is (core) x (squarefree
coprime part), with core powerful and R(core) = c.  Usage: python3 a063880_powerful_survey.py 1e16"""
from math import isqrt
import sys
X=int(float(sys.argv[1]))
def primes(n):
    s=bytearray([1])*(n+1); s[0]=s[1]=0
    for i in range(2,isqrt(n)+1):
        if s[i]: s[i*i::i]=bytearray(len(s[i*i::i]))
    return [i for i in range(n+1) if s[i]]
P=primes(isqrt(X)+1)
res={}; count=[0]
def rec(idx,n,num,den,fac):
    count[0]+=1
    if fac and num%den==0 and num//den>=2:
        res.setdefault(num//den,[]).append((n,fac))
    for j in range(idx,len(P)):
        p=P[j]
        if n*p*p>X: break
        pe=p*p; e=2
        while n*pe<=X:
            rec(j+1,n*pe,num*((pe*p-1)//(p-1)),den*(1+pe),fac+[(p,e)])
            pe*=p; e+=1
rec(0,1,1,1,[])
print('powerful numbers checked (incl. 1):',count[0])
for c in sorted(res): print(c,sorted(res[c]))
