from sympy import *
g,a,t,nu,b,p,q=symbols('g a t nu b p q',integer=True,positive=True)
P=g*a+1
cp=P**2-P+1
B1=t*(2*a*g+cp)+2*g
Disc=expand(B1**2+4*t*a**2*g**2*(2*g*(P**2+P+1)-t))
print(factor(Disc))
D2=expand(Disc.subs(t,a*nu-2*g))
print(factor(D2))
print(collect(D2,a))
# check quadratic in b
Q=g*b+1
T=a*Q**2+b*cp
eq=expand(t*T-2*(P**3-Q))
print(collect(eq,b))
