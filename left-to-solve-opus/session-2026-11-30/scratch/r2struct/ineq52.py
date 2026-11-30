from sympy import *
P,t=symbols('P t')
Cp=P**5-P**4+P**2-P+1; G=P**4+2*P**3-3*P**2+3*P-1; K=5*P**5-2*P**3+2*P+2
e=expand(((2*P-1)*Cp-2*G)**2*(2*P-1)-K*G**2)
print("deg",degree(e,P),"lead",LC(e,P))
rr=[r for r in real_roots(Poly(e,P))]
print("real roots approx:",[float(r) for r in rr])
f=Poly(expand(e.subs(P,13+t)),t)
print("P=13+t coeffs all >=0:", all(c>=0 for c in f.all_coeffs()))
# also U>2 for p>=5 and the 'q>U-1.5' derivation needs U>=10
U=lambda p: Rational((2*p-1)*(p**5-p**4+p**2-p+1), p**4+2*p**3-3*p**2+3*p-1)
print("U(5),U(11),U(17)=",float(U(5)),float(U(11)),float(U(17)))
