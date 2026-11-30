from sympy import symbols, expand, series, simplify, Poly, factor
import sys; sys.path.insert(0,'.')
from rtlib import rt, y0
from base2 import c_pp
x=symbols('x')
def cpoly(e):
    s=1;k=e
    while k>0: s+=x**k-x**(k-1); k-=3
    return expand(s)
def eps(e): return {1:x*x+x,2:x*x+1,0:x+1}[e%3]
D=x*x+x+1
def rtp(b):
    if b%3==0: return 2+2*sum((-1)**k*x**k for k in range(2,b))
    return 2+2*sum((-1)**((k-1)//2)*x**k for k in range(1,b,2))
for b in range(2,31):
    if b%3==1: continue
    r=expand(rtp(b)); z=simplify((r*eps(b)-2*D)/x**b)
    # z must be a polynomial in {±2, ±2x}
    assert z in (2,-2,2*x,-2*x), (b,z)
    y=simplify((r*cpoly(b)-2)/x**b); assert Poly(y,x).is_polynomial if hasattr(Poly(y,x),'is_polynomial') else True
    # kappa: k ≡ -rt(-1)*(-1)^b mod 3 (since q≡-1 mod 3)
    kap=(-r.subs(x,-1)*(-1)**b)%3
    # numeric bound check |rt(q)| < 2(q^b-1)/(q-1) for q=5,11,17
    for q in (5,11,17,23):
        assert abs(rt(q,b))<=2*(q**b-1)//(q-1)
        assert (rt(q,b)*c_pp(q,b)-2)%q**b==0
    print(b,'z=',z,'kappa=',kap, 'y0 deg', Poly(expand(y),x).degree())
