import sys, os, random, time
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from a063880lib import *
from two_last import solve_pair
rng=random.Random(7)
ps=primes_upto(400)[2:]
n=0; t0=time.time()
for trial in range(int(sys.argv[1]) if len(sys.argv)>1 else 60):
    k=rng.choice([0,1])  # extra components to make U generic
    comps=[]
    pool=rng.sample(ps,2+k)
    for x in pool: comps.append((x,rng.choice([2,3])))
    U=(1,1)
    for c in comps: U=mul(U,r(*c))
    pert=rng.random()<0.3
    if pert:   # perturb -> usually no solution
        U=red(U[0]*7+1,U[1]*7)
    if U[0]<=U[1]: continue
    try: fA=factor(U[0]); fB=factor(U[1])
    except ArithmeticError: continue
    for counts in ((2,0),(1,1),(0,2)):
        w=solve_pair(U,4,frozenset(),counts,fA,fB,prefer='window')
        d=solve_pair(U,4,frozenset(),counts,fA,fB,prefer='divisor')
        assert w==d,(U,counts,w,d)
        n+=1
    if k==0 and not pert:
        (p,e),(q,f)=sorted(comps)
        c=((e==2)+(f==2),(e==3)+(f==3))
        assert (p,e,q,f) in solve_pair(U,4,frozenset(),c,fA,fB,prefer='divisor')
print("cross-validated",n,"instances in %.1fs"%(time.time()-t0))
