import sympy as sp
x,y=sp.symbols('x y')
idx=[3,4,6,5,8,10,12]
P={m:sp.cyclotomic_poly(m,x) for m in idx}
# brute force check of all coincidences Phi_m(a)=Phi_n(b), a,b in [2,3000], (m,a)!=(n,b)
vals={}
for m in idx:
    f=sp.lambdify(x,P[m])
    for a in range(2,3001):
        vals.setdefault(int(f(a)),[]).append((m,a))
co=[(v,l) for v,l in vals.items() if len(l)>1]
fam=lambda m,a,n,b: (m,n)==(3,6) and b==a+1 or (m,n)==(8,4) and b==a*a or (m,n)==(12,6) and b==a*a or (m,n)==(12,3) and b==a*a-1
other=[]
for v,l in co:
    for i in range(len(l)):
        for j in range(len(l)):
            if i!=j:
                (m,a),(n,b)=l[i],l[j]
                if not fam(m,a,n,b) and not fam(n,b,m,a): other.append((v,l[i],l[j]))
print('coincidences outside the 4 families (a,b<=3000):',sorted(set(other)))
print('identities:',[sp.expand(P[3].subs(x,x)-P[6].subs(x,x+1)), sp.expand(P[8]-P[4].subs(x,x**2)), sp.expand(P[12]-P[6].subs(x,x**2)), sp.expand(P[12]-P[3].subs(x,x**2-1))])
# sandwich checks
c=sp.expand
print(c(16*P[5]-(4*x**2+2*x+1)**2), '|', c((4*x**2+2*x+2)**2-16*P[5]))
print(c(4*P[5]-(2*x**2+x)**2), '|', c((2*x**2+x+1)**2-4*P[5]))
print(c(4*P[10]-(2*x**2-x)**2), '|', c((2*x**2-x+1)**2-4*P[10]))
from sympy import isprime
pr=[(v,l) for v,l in co if sum(isprime(a) for m,a in l)>=2]
print('values with >=2 prime-base representations:',[(v,[t for t in l if isprime(t[1])]) for v,l in pr])
