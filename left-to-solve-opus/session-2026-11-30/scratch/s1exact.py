from fractions import Fraction as F
from sympy import primerange
P=[p for p in primerange(3,200) if p%3==2]
prod=F(4,7)
for i,p in enumerate(P):
    prod*=F(p*p,p*p+p+1)
    print(i+1,p,float(prod), float(prod-F(1,3)))
    if prod<F(1,3): break
