import sympy as sp
p,q=sp.symbols('p q')
cP=p**3-p**2+1; cR=q**3-q**2+1
P=p**3; R=q**3
d=sp.expand(P*R-cP*cR)
Nk=sp.expand(2*(P*R-1))
Nv=sp.expand(2*((p**3-q)*cP-(p**2-1)*(q**2+1)))
Nw=sp.expand(2*((q**3-p)*cR-(q**2-1)*(p**2+1)))
# check q^3 Nv = cP Nk - (2q^2+2) d
print(sp.expand(q**3*Nv-(cP*Nk-(2*q**2+2)*d)))
G=sp.groebner([d,Nk,Nv,Nw],p,q,order='grevlex')
for g in G.exprs:
    print(sp.Poly(g,p,q).total_degree(), sp.factor(g))
