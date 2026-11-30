from cf import c_pe
from fractions import Fraction
from sympy import primerange, symbols, expand, Poly, Rational
# N5 sanity: for a>=3, q>=2p^2-p => 2(Q-1)/delta > 2p-1
bad=0
for p in [5,11,17,23,29,41,101]:
    for a in [3,5,6,8,9]:
        for b in [2,3,5,6]:
            for q in [2*p*p-p, 2*p*p-p+1, 2*p*p, 3*p*p, p**3]:
                Q=p**a*q**b; d=Q-c_pe(p,a)*c_pe(q,b)
                if not Fraction(2*(Q-1),d) > 2*p-1: bad+=1; print("N5 fail",p,a,b,q)
print("N5 bad",bad)
# (5,2) explicit inequalities for p>=17:  U-2 > sqrt(K/(2p-1))+2
P=symbols('P')
Cp=P**5-P**4+P**2-P+1; G=P**4+2*P**3-3*P**2+3*P-1; K=5*P**5-2*P**3+2*P+2
e1=expand((2*P-1)*Cp-Rational(19,10)*P**2*G)   # U>1.9p^2  <=> e1>0
e2=expand((Rational(16,10)*P**2-2)**2*(2*P-1)-K) # sqrt(K/(2p-1)) < 1.6p^2-2  <=> e2>0
for e,name in [(e1,'U>1.9p^2'),(e2,'sqrt(K/(2p-1))<1.6p^2-2')]:
    # check positivity for P>=17 by substituting P=17+t and checking all coeffs >=0
    t=symbols('t'); f=Poly(expand(e.subs(P,17+t)),t)
    print(name, "coeffs (P=17+t):", [float(c) for c in f.all_coeffs()], all(c>=0 for c in f.all_coeffs()))
print("1.9p^2 - 2 > 1.6p^2 + 2 for p>=17:", 0.3*17**2>4)
