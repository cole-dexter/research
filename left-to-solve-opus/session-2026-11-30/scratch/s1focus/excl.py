from fractions import Fraction as Fr
from sympy import primerange
P=[p for p in primerange(3,10**5) if p%3==2]
def rho(p): return Fr(p*p,p*p+p+1)
def minomega(excl, rB_ub_fun):
    L=[p for p in P if p not in excl]
    prod=Fr(1);B=1
    for k,p in enumerate(L,1):
        prod*=rho(p); B*=p*p
        if not prod>rB_ub_fun(B): return k  # first k where bound fails: so omega_odd>=k
    return None
ub=lambda B: (Fr(1,3)+Fr(2,3*16*B))*Fr(7,4)
for ex in [[5],[11],[17],[23],[29],[41],[47],[53],[59],[71]]:
    k=minomega(set(ex),ub); print('even Q, excluded',ex,': omega_odd >=',k,' omega >=',k+1)
