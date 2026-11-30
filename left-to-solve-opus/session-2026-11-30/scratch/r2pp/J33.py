import sympy as sp
p,q=sp.symbols('p q')
cP=p**3-p**2+1; cR=q**3-q**2+1
d=sp.expand(p**3*q**3-cP*cR)
Nk=sp.expand(2*(p**3*q**3-1))
Nv=sp.expand(2*((p**3-q)*cP-(p**2-1)*(q**2+1)))
Nw=sp.expand(2*((q**3-p)*cR-(q**2-1)*(p**2+1)))
NL=sp.expand(Nk*(p+q-1)-2*p*q*d)   # L = NL/d
# H = k^2-2k - v w ; J = H - L^2 - 2L + 4
numJ=sp.expand(Nk**2-2*Nk*d-Nv*Nw-NL**2-2*NL*d+4*d**2)
P_=sp.Poly(numJ,p,q)
print('deg',P_.total_degree())
print(sp.factor(numJ))
# numeric check of J at sample points
import fractions
for (a,b) in [(101,131),(1001,1500),(10007,30011)]:
    val=numJ.subs({p:a,q:b}); dd=d.subs({p:a,q:b})
    print(a,b, float(val)/float(dd)**2)
