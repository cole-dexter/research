import mpmath as mp
from fractions import Fraction as F
from math import comb
mp.mp.dps=50
def f(m,y):
    c=mp.cos(y); s=mp.sin(y); r=mp.sqrt(4-c*c)
    E=r-2*s+1j*c; D=r+2*s+1j*c
    return mp.re(E**m/D**(m+1))/r
def J(m): return mp.quad(lambda y: f(m,y),[0,mp.pi/4,mp.pi/2])
L=lambda m: (-1)**m*sum((-4)**k*comb(2*k,k)*comb(m+k,m-k) for k in range(m+1))
v=[F(0)]
for mm in range(0,30):
    prev = v[mm-1] if mm>=1 else F(0)
    v.append((7*(2*mm+1)*v[mm]-mm*prev-2)/(mm+1))
for m in [0,1,2,5,10,20]:
    Delta=4/mp.pi*J(m)
    pred=mp.mpf(L(m))/3+2*mp.sqrt(3)/mp.pi*mp.mpf(v[m].numerator)/v[m].denominator
    print(m, mp.nstr(Delta,20), mp.nstr(Delta-pred,5), str(v[m]))
print("J0 - pi/12:", mp.nstr(J(0)-mp.pi/12,5))
# recurrence for J
for m in [0,1,3,8]:
    Jm1=J(m-1) if m>=1 else 0
    print("rec",m, mp.nstr((m+1)*J(m+1)-7*(2*m+1)*J(m)+m*Jm1+mp.sqrt(3),5))
