from sympy import *
p,q,u=symbols('p q u')
def cpe(P,e):
    s=1; i=0
    while 3*i<e:
        k=e-3*i; s+=P**k-P**(k-1); i+=1
    return expand(s)
def setup(a,b):
    Cp,Cq=cpe(p,a),cpe(q,b)
    Q=p**a*q**b; d=expand(Q-Cp*Cq)
    return Cp,Cq,Q,d
a,b=3,2
Cp,Cq,Q,d=setup(a,b)
dp=expand(p**a-Cp); dq=expand(q**b-Cq)
# s = 2p-2-u ; main eq: s*d = 2(Cp*Cq-1)
eq=expand((2*p-2-u)*d-2*(Cp*Cq-1))
sol=solve(eq,u)[0]
num,den=fraction(together(sol))
print("u =",factor(num),"/",factor(den))
print("den==d?",expand(den-d)==0, expand(den+d)==0)
L=expand((p+q)*num-2*p**2*den)
print("L=",factor(L))
