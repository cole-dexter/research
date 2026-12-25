from defs import *
from math import comb, factorial
from fractions import Fraction
for n in range(0, 12):
    f = [0]*(n+1)
    for k in range(2**n):
        f[wt(k)] += A347205(4*k+2)
    terms = [factorial(w+1)*f[w] for w in range(n+1)]
    A = [Fraction(factorial(n+1)*comb(n+3, n+1-m), factorial(m)) for m in range(n+2)]
    print(n, f, terms, [2*x for x in A])
