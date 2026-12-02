# DIAGNOSTIC ONLY: histogram of open-node shapes for a class run (short time limit).
import sys, os, time, collections
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import f2_class_search as M
from fractions import Fraction as Fr
al,be=int(sys.argv[1]),int(sys.argv[2]); TL=float(sys.argv[3])
T=Fr(int(sys.argv[4]),int(sys.argv[5])) if len(sys.argv)>5 else Fr(100,91)
pmin=int(sys.argv[6]) if len(sys.argv)>6 else 5
try:
    st=M.run(al,be,T,pmin,time.time()+TL); status="finished"
except TimeoutError as ex:
    st=ex.st; status="timeout (partial statistics)"
print(status, "nodes", st["nodes"])
for k,v in sorted(st.get("win",{}).items(), key=lambda kv:-kv[1][1])[:12]:
    print("  window", k, "count=%d total_width=%.3g max=%.3g" % v)
if st:
    h=collections.Counter()
    for o in st["open"]:
        if o[0]=="wide-window":
            need=o[3]; comps=o[5]
            big=any(c[0]!='S' and c[2][0]=='b' for c in comps)
            h[(tuple(sorted((k,v) for k,v in need.items() if v)), "big" if big else "exact")]+=1
        else: h[o[0]]+=1
    print(len(st["open"]), dict(h))
    for o in st["open"][:3]: print(" ", str(o)[:300])
