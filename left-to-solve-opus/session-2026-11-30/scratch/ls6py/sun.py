from mpmath import mp, mpf, sqrt, pi, binomial, nsum, inf
mp.dps = 50
from math import comb
def trinomial(n,b,c):
    # coeff of x^n in (x^2+bx+c)^n = sum_k C(n,2k)C(2k,k) b^(n-2k) c^k
    s=0
    for k in range(n//2+1):
        s += comb(n,2*k)*comb(2*k,k)*b**(n-2*k)*c**k
    return s
def series(a,b,c,d,e,f,z,K=400):
    s=mpf(0)
    for k in range(K):
        s += mpf((a*k+b)*comb(2*k,k)*trinomial(k,c,d)*trinomial(2*k,e,f))/mpf(z)**k
    return s
print(series(24,5,1,-12,8,-3,76**2), sqrt(38*(120+73*sqrt(3)))/(6*pi))
print(series(585,136,8,-9,7,-9,-(85**2)), 85*sqrt(255)/(6*pi))
print(series(16,3,19,-20,9,-5,-(202**2)), 43*sqrt(101)/(75*pi))
# 2506.01870
s33=sqrt(33)
x=32*(91*s33-523)
def term(k):
    return x**k/(mpf(k)**3*mpf(comb(2*k,k))**2*comb(3*k,k))*((91*s33+891)*k-33*s33-225)
S=sum(term(k) for k in range(1,200))
def chi3(k): return 1 if k%3==1 else (-1 if k%3==2 else 0)
def chi11(k):
    r=k%11
    if r==0: return 0
    return 1 if r in (1,3,4,5,9) else -1
from mpmath import zeta
# L(2,chi) via Hurwitz zeta
def L(chi,q):
    return sum(chi(a)*zeta(2,mpf(a)/q) for a in range(1,q+1))/q**2
L3=L(chi3,3); L11=L(chi11,11)
print(S, 320*(mpf(11)/3*s33*L11-27*L3))
