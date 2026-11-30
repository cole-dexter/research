from fractions import Fraction as Fr
from mpmath import mp, mpf, log
from sympy import primerange
mp.dps=50
P=[p for p in primerange(3,10**7) if p%3==2]
def need(primes, target):
    # smallest k such that prod of rho over first k primes < target (log scale, mp)
    lt=log(mpf(target)); s=mpf(0)
    for k,p in enumerate(primes,1):
        s+=log(mpf(p*p)/(p*p+p+1))
        if s<lt: return k,p
    return None
# even Q, generic: odd part B needs prod rho < 7/12*(1+eps)
print('even, 5|Q allowed, target 7/12:', need(P, mpf(7)/12*(1+mpf(10)**-25)))
print('even, 5 not|Q, target 7/12:', need([p for p in P if p!=5], mpf(7)/12*(1+mpf(10)**-25)))
print('even, e2=4 (5 excluded), target 8/15:', need([p for p in P if p!=5], mpf(8)/15*(1+mpf(10)**-25)))
print('even, e2=7, target 64/111:', need(P, mpf(64)/111*(1+mpf(10)**-25)))
print('odd Q, target 1/3:', need(P, mpf(1)/3*(1+mpf(10)**-25)))
