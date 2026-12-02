# Probe: at m=2 nodes of the (nP,nQ) search, record U-1 (range of p ~ 1/(U-1)) without enumerating.
import sys, os, math
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from a063880lib import *
import search_100_91_e23 as S
nP,nQ=int(sys.argv[1]),int(sys.argv[2])
hist={}
cnt=[0]
hard=[]
def go(res, idx, c2, c3):
    m=c2+c3
    if m==2:
        cnt[0]+=1
        w=res[1]/(res[0]-res[1])  # ~ 1/(U-1), float only for statistics
        k=int(math.log10(w)); hist[k]=hist.get(k,0)+1
        return
    W=res[1]/(res[0]-res[1])
    if W*m*1.5>S.PR[-1]:
        hard.append((m,W)); return
    i=idx
    while True:
        p=S.PR[i]
        if not S_bound(res,i,m): break
        for e,c in ((2,c2),(3,c3)):
            if c==0: continue
            v=r(p,e)
            if v[0]*res[1]>=v[1]*res[0]: continue
            go(div(res,v),i+1,c2-(e==2),c3-(e==3))
        i+=1
def S_bound(res,i,m):
    ps=S.nth_primes_from(i,m); num=den=1
    for p in ps:
        a,b=r(p,3); num*=a; den*=b
    return num*res[1]>=den*res[0]
go((100,91),2,nP,nQ)
print("hard",len(hard),sorted(hard,key=lambda x:-x[1])[:10]);print("m=2 nodes",cnt[0]," histogram log10(1/(U-1)):",sorted(hist.items()))
