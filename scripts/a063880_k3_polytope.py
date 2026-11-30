"""2b, k=3: exact exponent-space check (no number search).
For each admissible exponent pattern (e1,e2,e3), e_i<=EMAX, decide whether the
'uncovered polytope' is nonempty: sizes x_i = log q_i / log N with min x = 1,
x_i in [1,13] (section 13), and every integer quantity Q_{F,S,L} whose
non-vanishing is guaranteed (sign if S or L empty; Lemma C if W(F)<=|S|)
satisfies g >= 0, where
  g = 1 + sum_F e x + sum_S x + max({-e x : S} u {-x : L}).
Each g>=0 is a disjunction of linear constraints; feasibility by DFS + LP."""
import itertools, sys
from scipy.optimize import linprog
def v2(n):
    c=0
    while n%2==0: n//=2; c+=1
    return c
def admissible(es): return sum(v2(e+1)-1 for e in es if e%2)==1+sum(1 for e in es if e%2==0)
def W(F,es): return sum(v2(es[i]+1)-1 for i in F if es[i]%2)-sum(1 for i in F if es[i]%2==0)
def constraints(es):
    out=set()
    for assign in itertools.product('FSL',repeat=3):
        F=[i for i in range(3) if assign[i]=='F'];S=[i for i in range(3) if assign[i]=='S'];L=[i for i in range(3) if assign[i]=='L']
        if not (S or L) or not (F or S): continue
        if S and L and W(F,es)>len(S): continue
        base=[0]*3
        for i in F: base[i]+=es[i]-(1 if (REDUCE and es[i]%2) else 0)   # odd e: Phi_2=(q+1) cancels
        for i in S: base[i]+=1
        terms=[]
        for i in S: t=base[:]; t[i]-=es[i]; terms.append(tuple(t))
        for i in L: t=base[:]; t[i]-=1; terms.append(tuple(t))
        out.add(tuple(sorted(set(terms))))          # need: 1 + t.x >= 0 for some t
    # drop disjunctions implied by x>=1 trivially (some term with all coeffs >=0)
    out=[c for c in out if not any(min(t)>=0 for t in c)]
    return sorted(out,key=len)
def feasible(es,i0):
    cons=constraints(es)
    bounds=[(1,1) if i==i0 else (1,13) for i in range(3)]
    def lp(chosen):
        A=[[-c for c in t] for t in chosen]; b=[1]*len(chosen)
        r=linprog([0,0,0],A_ub=A or None,b_ub=b or None,bounds=bounds,method='highs')
        return r.status==0, (r.x if r.status==0 else None)
    def dfs(chosen):
        ok,x=lp(chosen)
        if not ok: return None
        viol=[c for c in cons if not any(1+sum(a*v for a,v in zip(t,x))>=-1e-9 for t in c)]
        if not viol: return x
        for t in viol[0]:
            r=dfs(chosen+[t])
            if r is not None: return r
        return None
    return dfs([])
REDUCE=False
if __name__=='__main__':
    EMAX=int(sys.argv[1]); REDUCE=len(sys.argv)>2
    pats=[es for es in itertools.product(range(2,EMAX+1),repeat=3) if es[0]<=es[1]<=es[2] and admissible(es)]
    surv=[]
    for es in pats:
        for i0 in sorted(set(range(3))):
            x=feasible(es,i0)
            if x is not None: surv.append((es,i0,[round(float(v),3) for v in x])); break
    print(len(pats),'patterns; survivors:',len(surv))
    for s in surv: print(s)
