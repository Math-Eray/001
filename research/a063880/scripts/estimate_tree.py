# STATISTICS ONLY (floats): estimate size of the (nP,nQ) 100/91 tree by level, and m=2 window widths.
import sys, math, random
sys.path.insert(0,'.')
from a063880lib import primes_upto
PR=primes_upto(3*10**7)
def rv(p,e): return (p*p+p+1)/(p*p+1) if e==2 else (p*p+1)/(p*p-p+1)
nP,nQ=int(sys.argv[1]),int(sys.argv[2]); depth_stop=int(sys.argv[3])
cnt={}; widths=[]
def go(res,i,c2,c3,d):
    m=c2+c3
    cnt[d]=cnt.get(d,0)+1
    if m==2 or d==depth_stop:
        widths.append(m/(res-1)); return
    while i<len(PR):
        p=PR[i]
        if rv(p,3)**m < res*(1-1e-12): break
        for e,c in ((2,c2),(3,c3)):
            if c and rv(p,e)<res: go(res/rv(p,e),i+1,c2-(e==2),c3-(e==3),d+1)
        i+=1
go(100/91,2,nP,nQ,0)
print("nodes per depth",cnt)
ws=sorted(widths); n=len(ws)
print("leaf-window count",n,"sum widths %.3g"%sum(ws),"median %.3g"%ws[n//2],"max %.3g"%ws[-1])
