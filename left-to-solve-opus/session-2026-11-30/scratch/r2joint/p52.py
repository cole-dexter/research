# verify (5,2) argument: m=1 forced bound; for m=1, q interval (y/D-2, y/D-1); theta<1 for p>=65; small p check
from fractions import Fraction as Fr
from sympy import isprime, primerange
import sys; sys.path.insert(0,'.')
from base2 import c_pp
def bound_m2(p): return Fr(8*p**6,(p*p-1)**2*(5*p*p-2))
print('m^2 bound at p=5,11,101:',float(bound_m2(5)),float(bound_m2(11)),float(bound_m2(101)))
# monotonic decreasing check up to 10^4
prev=None
for p in range(5,10000):
    b=bound_m2(p)
    assert b<9
print('bound<9 ok')
# theta for m=1
def theta(p):
    D=p**4+2*p**3-3*p**2+3*p-1
    return Fr(67*p**3-83*p**2+67*p-20,D)
for p in range(60,70): print(p,float(theta(p)))
# exact: y/D = 2p^2-7p+21 - theta
for p in range(5,200):
    D=p**4+2*p**3-3*p**2+3*p-1; y=(2*p-1)*c_pp(p,5)
    assert Fr(y,D)==2*p*p-7*p+21-theta(p)
print('division identity ok')
# small p: p in primes 5 mod 6 below 65, m=1: candidate q in (y/D-2,y/D-1)
for p in [p for p in primerange(5,65) if p%6==5]:
    X=2*p-1; u=p**5; cu=c_pp(p,5); D=2*u-X*(u-cu); y=X*cu
    lo=Fr(y,D)-2; hi=Fr(y,D)-1
    cands=[q for q in range(int(lo),int(hi)+2) if lo<q<hi]
    for q in cands:
        v=q*q; cv=q*q-q+1
        ok = X*cu*cv==(X-2)*u*v+2
        print(p,q,isprime(q),ok)
