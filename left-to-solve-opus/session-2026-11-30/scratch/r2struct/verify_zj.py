from sympy import *
q,j=symbols('q j')
def alpha(P,e): return sum(P**k for k in range(e) if k%3==(e-1)%3)
def beta(P,e): return sum(P**k for k in range(e) if k%3!=(e-1)%3)
for b in [2,3,5,6,8,9,11,12,14,15,17,18]:
    be=beta(q,b); sig=sum(q**k for k in range(b)); D=q*q+q+1
    y=(j*q**b+2*sig)/be     # x c(A) from (II)
    Z=y*(q+1)-(2+j*(q-1))*D
    if b%3==0:
        m=b//3; S=sum(q**(3*i) for i in range(m))
        print(b, simplify(Z - j/S)==0, factor(be-(1+q)*S)==0)
    else:
        m=(b-2)//3; S=sum(q**(3*i) for i in range(m))
        print(b, simplify(Z*be-(j*(q*q+1)+2*q))==0, expand(be-(1+q*q*(1+q)*S))==0)
