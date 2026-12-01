import json, sys, time
from collections import defaultdict
from ortools.sat.python import cp_model
D=json.load(open(sys.argv[1])); TL=float(sys.argv[2])
cols=D['cols']; rows=D['rows']
m=cp_model.CpModel()
x=[m.NewBoolVar(f"x{j}") for j in range(len(cols))]
byrow=defaultdict(list); bp=defaultdict(list)
for j,(pe,col) in enumerate(cols):
    bp[pe[0]].append(j)
    for l,k in col.items(): byrow[int(l)].append((k,j))
for l,terms in byrow.items():
    m.Add(sum(k*x[j] for k,j in terms)==(1 if l==2 else 0))
for js in bp.values():
    if len(js)>1: m.Add(sum(x[j] for j in js)<=1)
m.Add(sum(x)>=1)
s=cp_model.CpSolver(); s.parameters.max_time_in_seconds=TL; s.parameters.num_workers=2
t=time.time(); st=s.Solve(m)
print('status',s.StatusName(st),'time %.0f'%(time.time()-t),flush=True)
if st in (cp_model.OPTIMAL,cp_model.FEASIBLE):
    sel=[cols[j][0] for j in range(len(cols)) if s.Value(x[j])]
    print('SOLUTION size',len(sel)); json.dump(sel,open('SOLUTION.json','w'))
