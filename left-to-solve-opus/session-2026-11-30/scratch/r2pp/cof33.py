import sympy as sp, itertools
p,q=sp.symbols('p q')
cP=p**3-p**2+1; cR=q**3-q**2+1
d=sp.expand(p**3*q**3-cP*cR)
Nk=sp.expand(2*(p**3*q**3-1))
Nv=sp.expand(2*((p**3-q)*cP-(p**2-1)*(q**2+1)))
Nw=sp.expand(2*((q**3-p)*cR-(q**2-1)*(p**2+1)))
g5=sp.expand(p**5 - p**4 + p**3 - p**2*q - p*q**2 + p*q - p + q**5 - q**4 + q**3 - q + 1)
def mons(deg):
    return [p**i*q**j for i in range(deg+1) for j in range(deg+1-i)]
def solve(target,degs):
    gens=[d,Nk,Nv,Nw]
    unk=[];expr=0
    for G,dg in zip(gens,degs):
        for mo in mons(dg):
            c=sp.Symbol('c%d'%len(unk)); unk.append(c); expr+=c*mo*G
    eqs=sp.Poly(sp.expand(expr-target),p,q).coeffs()
    sol=sp.solve(eqs,unk,dict=True)
    return sol,unk
for degs in [(1,0,0,0),(1,1,1,1),(2,1,1,1)]:
    sol,unk=solve(g5,degs)
    print(degs, sol[:1] if sol else None)
