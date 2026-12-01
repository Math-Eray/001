import sys, json
from collections import defaultdict
hits=[tuple(map(int,l.split())) for l in open(sys.argv[1])]
B=int(sys.argv[2])
def fac(v):
    d={};c=0
    while v%2==0: v//=2; c+=1
    if c: d[2]=c
    q=3
    while q*q<=v and q<=B:
        while v%q==0: v//=q; d[q]=d.get(q,0)+1
        q+=2
    if v>1: d[v]=d.get(v,0)+1
    return d
cols=[]
for p,e in hits:
    num,den=((p*p+p+1,p*p+1) if e==2 else (p*p+1,p*p-p+1))
    col=defaultdict(int)
    for l,k in fac(num).items(): col[l]+=k
    for l,k in fac(den).items(): col[l]-=k
    cols.append(((p,e),{l:k for l,k in col.items() if k}))
alive=set(range(len(cols)))
while True:
    cnt=defaultdict(list)
    for j in alive:
        for l in cols[j][1]:
            if l!=2: cnt[l].append(j)
    kill={js[0] for l,js in cnt.items() if len(js)==1}
    for l,js in cnt.items():
        if len({cols[j][1][l]>0 for j in js})==1: kill|=set(js)
    if not kill: break
    alive-=kill
rows=sorted({l for j in alive for l in cols[j][1]})
print('hits',len(cols),'pruned',len(alive),'rows',len(rows))
json.dump({'cols':[[cols[j][0],{str(k):v for k,v in cols[j][1].items()}] for j in sorted(alive)],'rows':rows},open(sys.argv[3],'w'))
