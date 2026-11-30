from fractions import Fraction as Fr
from sympy import primerange
P=[p for p in primerange(2,1000) if p%3==2]
prod=Fr(1); Qmin=1
for r,p in enumerate(P,1):
    prod*=Fr(p*p,p*p+p+1); Qmin*=p*p
    print(r,p,float(prod), prod>Fr(1,3)+Fr(2,3*Qmin))
    if prod<Fr(1,3): break
