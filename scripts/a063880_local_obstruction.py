"""Local (all-k) obstruction test for the odd case: per component (x,e) record
 (v2 diff, unit mod 16, v3 diff, unit mod 9, v5 diff, unit mod 5) of sigma(x^e)/(1+x^e);
 ask whether the target 'factor 2' is reachable as a sum (monoid)."""
from math import gcd
sig=lambda x,e:(x**(e+1)-1)//(x-1)
def split(n,l):
    v=0
    while n%l==0: n//=l; v+=1
    return v,n
MODS={2:16,3:9,5:25}
def contrib(x,e):
    s=sig(x,e); u=1+x**e; out=[]
    for l,M in MODS.items():
        vs,us=split(s,l); vu,uu=split(u,l)
        out.append(vs-vu); out.append(us*pow(uu,-1,M)%M)
    return tuple(out)
C=set()
for x in range(3,3000,2):
    for e in range(2,40):
        C.add(contrib(x,e))
print("distinct component types:",len(C))
target=(1,1,0,1,0,1)
# BFS on the monoid with bounded integer coordinates
B=4
start=(0,1,0,1,0,1); seen={start}; frontier=[start]
def add(a,c):
    r=[]
    for i,(l,M) in enumerate(MODS.items()):
        r.append(a[2*i]+c[2*i]); r.append(a[2*i+1]*c[2*i+1]%M)
    return tuple(r)
found=False
while frontier and not found:
    nf=[]
    for a in frontier:
        for c in C:
            b=add(a,c)
            if max(abs(b[0]),abs(b[2]),abs(b[4]))>B or b in seen: continue
            if b==target: found=True; break
            seen.add(b); nf.append(b)
        if found: break
    frontier=nf
print("target reachable (local data mod 16, 9, 25):",found, "states:",len(seen))
