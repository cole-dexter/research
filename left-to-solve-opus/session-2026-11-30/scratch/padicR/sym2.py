from sympy import *
g,P,R=symbols('g P R',positive=True)  # P=P', R=Q'
p=1+g*P; q=1+g*R
Q=p**2*q**2; cp=p**2-p+1; cq=q**2-q+1
d=expand(Q-cp*cq)
num=expand((4+2*g*(P+R))*d-2*(Q-1))
print("delta=",factor(d))
print("num=",factor(num))
print("num/(P*R*delta)=",factor(num/(P*R*d)))
