from fractions import Fraction as Fr
from sympy import primerange
P=[p for p in primerange(3,10**5) if p%3==2]
def rho(p): return Fr(p*p,p*p+p+1)
def r2(p): return Fr(p*p-p+1,p*p)
def minomega_sq(sq):
    # even Q, with q^2 || Q for q in sq (so r(q^2) exactly), other odd primes rho-bounded
    fixed=Fr(1)
    for q in sq: fixed*=r2(q)
    L=[p for p in P if p not in sq]
    prod=fixed;B=1
    for q in sq: B*=q*q
    for k,p in enumerate(L,1):
        prod*=rho(p); B*=p*p
        if not prod>(Fr(1,3)+Fr(2,3*16*B))*Fr(7,4): return k+len(sq)
for sq in [[5],[11],[17],[23],[29],[41],[47]]:
    print('even Q with',sq,'^2 exactly: omega_odd >=',minomega_sq(sq))
