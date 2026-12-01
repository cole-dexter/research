# Symbolic derivation of the polynomial ODE for y (R = P y), audit-own.
from sympy import *
r,w=symbols('r w')
rm,rp,rc,r0=Rational(19,20),Integer(1),Integer(2),Rational(-79,20)
Lam=Rational(1200,4301)
Delta=expand(-Lam/3*(r-rm)*(r-rp)*(r-rc)*(r-r0))
f=Delta/r**2
kp=Rational(9,782); kc=Rational(147,2024); km=Rational(20580,1552661)
assert simplify(diff(f,r).subs(r,rp)/2-kp)==0 and simplify(-diff(f,r).subs(r,rc)/2-kc)==0 and simplify(-diff(f,r).subs(r,rm)/2-km)==0
ap=km/(2*kp); ac=km/(2*kc)       # omega = km*w ; a=-i w ap, c=-i w ac
S1=ap/(r-1)+ac/(r-2)
T1=expand(cancel(Delta*S1))
qt=expand((r-rm)*(r-r0))
U=cancel((km**2*r**4-T1**2)*qt/Delta)
assert U.is_polynomial(r); U=expand(U)
# verify ODE: Delta y''+(Delta'-2 i w T1) y' + (w^2 U - i w T1' - L) y = 0  <=>  (Delta R')'+(om^2 r^4/Delta - L)R=0, R=P y
y=Function('y')(r); L=symbols('L')
P=(r-1)**(-I*w*ap)*(2-r)**(-I*w*ac)
R=P*y
lhs=diff(Delta*diff(R,r),r)+((km*w)**2*r**4/Delta-L)*R
rhs=P*(Delta*qt*diff(y,r,2)+(diff(Delta,r)-2*I*w*T1)*qt*diff(y,r)+(w**2*U-(I*w*diff(T1,r)+L)*qt)*y)/qt
chk=simplify(expand(simplify((lhs-rhs)/P)))
print('ODE check (should be 0):',chk)
print('Delta',Poly(Delta,r).all_coeffs()[::-1])
print('T1',Poly(T1,r).all_coeffs()[::-1])
print('U',Poly(U,r).all_coeffs()[::-1])
import json
json.dump(dict(qt=[str(c) for c in Poly(qt,r).all_coeffs()[::-1]],Delta=[str(c) for c in Poly(Delta,r).all_coeffs()[::-1]],T1=[str(c) for c in Poly(T1,r).all_coeffs()[::-1]],U=[str(c) for c in Poly(U,r).all_coeffs()[::-1]]),open('polys.json','w'))
