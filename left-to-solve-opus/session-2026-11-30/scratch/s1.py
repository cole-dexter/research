from fractions import Fraction as Fr
from sympy import primerange
from math import prod
ps=[p for p in primerange(2,10**7) if p%3==2]
L=lambda p: Fr(p*p,p*p+p+1)
# with 2
pr=Fr(1); k=0
for p in ps:
    pr*=L(p); k+=1
    if k in (9,10,11): print(k,p,float(pr))
    if pr<Fr(1,3): print("with 2: first k with prod<1/3:",k,p,float(pr)); break
# exact: product of first 10 > 1/3 + margin
pr10=prod(L(p) for p in ps[:10]); print("prod10",float(pr10), pr10>Fr(1,3))
# without 2
import math
lp=0.0; k=0
for p in ps[1:]:
    lp+=math.log(p*p/(p*p+p+1)); k+=1
    if lp<math.log(1/3): print("without 2: k",k,"last p",p); break
else: print("without 2 not reached up to 1e7, k=",k, math.exp(lp))
Qmin=prod(p*p for p in ps[:11]); print("Qmin(11 primes, squares)~%.3e"%Qmin)
