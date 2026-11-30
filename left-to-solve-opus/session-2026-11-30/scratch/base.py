from sympy import primerange, factorint
from fractions import Fraction
def cpe(p,e):
    s=1; k=e
    while k>0:
        s+= p**k - p**(k-1); k-=3
    return s
def brute_c(n):
    return len(set(pow(x,3,n) for x in range(n)))
# verify formula
for p in [2,5,11,17]:
    for e in range(1,6):
        if p**e<200000:
            assert cpe(p,e)==brute_c(p**e),(p,e)
print("formula ok")
def v(n,p):
    k=0
    while n%p==0: n//=p;k+=1
    return k
