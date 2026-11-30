from sympy import *
p,q=symbols('p q')
Q=p**2*q**2; cp=p**2-p+1; cq=q**2-q+1
d=expand(Q-cp*cq); F=p**2+p*q+q**2+1
print(expand(2*(p+q)*d-2*(Q-1)-2*(p-1)*(q-1)*F))
print(expand((p+q+1)*F+d-(p+q)*((p+q)**2+2)))
