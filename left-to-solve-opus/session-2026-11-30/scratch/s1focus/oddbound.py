# exact verification: odd Q with omega<=22384 cannot satisfy 3c(Q)=Q+2
from sympy import primerange
from math import prod
from fractions import Fraction as Fr
P=[p for p in primerange(5,600000) if p%3==2]
K=22384
ps=P[:K]
print('last prime',ps[-1])
def tprod(xs):
    while len(xs)>1:
        xs=[xs[i]*xs[i+1] if i+1<len(xs) else xs[i] for i in range(0,len(xs),2)]
    return xs[0]
num=tprod([p*p for p in ps]); den=tprod([p*p+p+1 for p in ps])
# claim A: prod_{first K} rho > 1/3 + 10^-20  <=> 3*10^20*num > (10^20+3)*den
print('claimA', 3*10**20*num > (10**20+3)*den)
# also show prod over first K+1 is < 1/3 (so bound is sharp for this method)
p=P[K]; print('next prime',p, 3*num*p*p < den*(p*p+p+1))
# claim B: for k<=9, prod_{first k} rho > 1/2 ; and Q>=prod p^2 >= 10^25 for k>=10 (check)
pr=Fr(1)
for k in range(9): pr*=Fr(P[k]**2,P[k]**2+P[k]+1)
print('k=9 prod',float(pr), pr>Fr(1,2))
print('Qmin(10)>=10^25', prod(q*q for q in P[:10])>=10**25, prod(q*q for q in P[:10]))
