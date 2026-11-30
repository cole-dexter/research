from fractions import Fraction as Fr
from sympy import isprime, primerange, factorint
def cpe(p,e):
    # c(p^e) for p = 2 mod 3 (formula, also used formally for composite p)
    s=1; i=0
    while 3*i<e:
        k=e-3*i; s+= p**k - p**(k-1); i+=1
    return s
def cQ(fac):
    r=1
    for p,e in fac.items(): r*=cpe(p,e)
    return r
def rho(p): return Fr(p*p,p*p+p+1)
ADM=[p for p in primerange(2,10**6) if p%3==2]
