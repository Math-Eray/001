import sys, os, random
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from a063880lib import *
import search_100_91_e23 as S
# A2: exhaustive check on primes < 2000
ps = primes_upto(2000)
for p in ps[2:]:
    for e in (2,3):
        assert last_prime_reconstruct(r(p,e)) == [(p,e)], (p,e)
    # e>=4 values must not be reconstructed as e in {2,3}
    for e in range(4,9):
        assert last_prime_reconstruct(r(p,e)) == [], (p,e)
# non-ratio inputs
assert last_prime_reconstruct((100,91)) == []
# B1: random sets
rng = random.Random(1)
for _ in range(300):
    Sset = sorted(rng.sample(ps, rng.randint(1,6)))
    num=den=1
    for s in Sset: num*=s; den*=s-1
    assert euler_decode((num,den)) == ('REP', Sset), Sset
for U in [(100,91),(2,1),(3,1),(5,3),(7,5)]:
    print(U, euler_decode(U))
# perturbations must fail
assert euler_decode((106,48)) == ("REP",[2,13,53]); assert euler_decode((5,3))[0]=="NONE"
# search recovers planted solutions
for planted in ([(5,2),(7,3),(11,3)], [(7,2),(11,2),(13,3),(17,3)], [(11,3),(13,2),(19,3),(23,2),(29,3)]):
    T=(1,1)
    for pe in planted: T=mul(T,r(*pe))
    nP=sum(e==2 for _,e in planted); nQ=len(planted)-nP
    st,dt=S.run(nP,nQ,T,5)
    assert planted in st["sols"], (planted, st["sols"])
    print("recovered", planted, "nodes", st["nodes"], "sols", st["sols"])
print("ALL TESTS PASS")
