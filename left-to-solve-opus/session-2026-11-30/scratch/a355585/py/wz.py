import sympy as sp
from sympy.concrete.gosper import gosper_term
m,k=sp.symbols('m k', integer=True, nonnegative=True)
def a(M,K): return sp.binomial(2*K,K)*sp.binomial(M+K,2*K)*(-4)**K
t=(m+2)*a(m+2,k)+7*(2*m+3)*a(m+1,k)+(m+1)*a(m,k)
t=sp.combsimp(sp.expand_func(t))
R=gosper_term(t,k)
print("R =",sp.factor(R) if R is not None else None)
if R is not None:
    G=sp.simplify(R*t)
    print("G =",sp.factor(sp.combsimp(G)))
    # verify numerically
    for M in range(0,6):
        for K in range(0,M+3):
            Gf=lambda KK: sp.factor(R*t).subs({m:M,k:KK})
            pass
