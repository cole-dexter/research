from sympy import *
p,q=symbols('p q')
Q=p**2*q**2; cp=p**2-p+1; cq=q**2-q+1
d=expand(Q-cp*cq)
S=p+q+1
print(factor(d))
print(factor(expand((Q-1)*S-(p+1)*(q+1)*d)))
