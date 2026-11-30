"""Pruned DFS for spoof solutions of prod r(x_i,e_i) = target over odd x_i >= 3 (distinct, increasing).
Pruning: with m bases left, each >= y, the product is < (y/(y-1))^m; so need (y/(y-1))^m > t.
Last base solved exactly by bisection (r(z,g) is decreasing in z)."""
import sys, time
from fractions import Fraction as F
sig=lambda x,e:(x**(e+1)-1)//(x-1)
def rr(x,e): return F(sig(x,e),1+x**e)
EX=range(2,9)
def solve_last(t,lo):
    out=[]
    for g in EX:
        if rr(lo,g)<t: continue
        a,b=lo,lo
        while rr(b,g)>t: b=2*b+1
        while b-a>2:
            m=(a+b)//2
            if rr(m,g)>t: a=m
            else: b=m
        for z in range(max(lo,a-3),b+4):
            if z%2==1 and z>=lo and rr(z,g)==t: out.append((z,g))
    return out
def dfs(k,target,B,deadline):
    sols=[];nodes=[0];hit=[False]
    def go(path,P,last):
        if time.time()>deadline: raise TimeoutError
        m=k-len(path); t=target/P
        if m==1:
            for z,g in solve_last(t,last+2): sols.append(path+[(z,g)])
            return
        tf=float(t); y=last+2
        while (y/(y-1))**m>tf:
            if y>B: hit[0]=True; break
            for e in EX:
                rv=rr(y,e); Pn=P*rv
                if Pn>=target: continue
                # remaining m-1 bases > y must reach target/Pn
                if ((y+2)/(y+1))**(m-1) <= float(target/Pn): continue
                nodes[0]+=1
                go(path+[(y,e)],Pn,y)
            y+=2
    go([],F(1),1)
    return sols,(nodes[0],'cap hit' if hit[0] else 'cap NOT hit: exhaustive')
if __name__=="__main__":
    mode=sys.argv[1]; k=int(sys.argv[2]); B=int(sys.argv[3]); T=float(sys.argv[4])
    dl=time.time()+T
    if mode=="odd":
        try: s,n=dfs(k,F(2),B,dl); print("odd k=%d B=%d: spoofs=%s nodes=%s"%(k,B,s,n))
        except TimeoutError: print("odd k=%d B=%d: TIMEOUT"%(k,B))
    else:
        amax=int(sys.argv[5]); allsols=[]
        try:
            for a in range(2,amax+1):
                N=2**(a+1)-1; s,n=dfs(k,F(N+3,N),B,dl); allsols+= [(a,x) for x in s]
            print("even k=%d a<=%d B=%d: spoofs=%s (complete)"%(k,amax,B,allsols))
        except TimeoutError: print("even k=%d: TIMEOUT at a=%d, found %s"%(k,a,allsols))
