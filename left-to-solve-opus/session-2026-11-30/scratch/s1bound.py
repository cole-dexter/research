from fractions import Fraction
from sympy import primerange
import math
P=[p for p in primerange(2,3*10**6) if p%3==2]
# even Q: include 2 with r>4/7 ; odd Q: primes from 5
def need(primes, start):
    lp=math.log(start); k=0; logQ=0
    for p in primes:
        lp+=math.log(p*p/(p*p+p+1)); k+=1; logQ+=2*math.log(p)
        if lp<math.log(1/3): return k,p,logQ/math.log(10)
    return None
print("even Q (2 included, factor >4/7):", need(P[1:], 4/7))
print("odd Q:", need(P[1:],1.0))
