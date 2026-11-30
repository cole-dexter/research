# Exact rational verification of omega lower bounds for s=1 subcases.
from fractions import Fraction as Fr
from sympy import primerange
import sys
P=[p for p in primerange(3,700000) if p%3==2]
def rho(p): return Fr(p*p,p*p+p+1)
def check(primes, K, Rfun, label):
    # claim: if B has k<=K odd primes (from list 'primes', sorted), then prod_{first k} rho >= Rbound(k)
    # where Rbound(k) is an upper bound for r(B) valid when omega(B)=k. We verify prod_first_k rho > Rbound(k) for all k<=K.
    prod=Fr(1); Bmin=1
    for k in range(1,K+1):
        p=primes[k-1]; prod*=rho(p); Bmin*=p*p
        ub=Rfun(Bmin)
        if not prod>ub:
            print(label,'FAILS at k=',k,p); return False
    print(label,'verified for all k<=',K,' (last prime',primes[K-1],')'); return True
# Case even, 5 | Q allowed, generic 2-exponent: r(B)=r(Q)/r(2^e) < (1/3+2/(3Q))*(7/4); Q>=16*Bmin
check(P,9,lambda B: (Fr(1,3)+Fr(2,3*16*B))*Fr(7,4),'even generic')
# even, 5 not | Q
P5=[p for p in P if p!=5]
check(P5,66,lambda B: (Fr(1,3)+Fr(2,3*16*B))*Fr(7,4),'even, 5 not|Q')
# e2=4: r(B)=8/15+1/(15B), 5 not| B
check(P5,202,lambda B: Fr(8,15)+Fr(1,15*B),'e2=4')
# e2=7: 111 c(B)=64B+1 -> r(B)=64/111+1/(111B)
check(P,10,lambda B: Fr(64,111)+Fr(1,111*B),'e2=7')
