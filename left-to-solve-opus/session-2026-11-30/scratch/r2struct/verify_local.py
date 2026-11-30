# Verify local identities (I),(II) at q^b, and Z-relations, symbolically.
from sympy import *
q,x,cA,A,j=symbols('q x cA A j')
def cpe(P,e):
    s=1; i=0
    while 3*i<e:
        k=e-3*i; s+=P**k-P**(k-1); i+=1
    return expand(s)
def alpha(P,e): return sum(P**k for k in range(e) if k%3==(e-1)%3)
def beta(P,e): return sum(P**k for k in range(e) if k%3!=(e-1)%3)
def Eq(P,e): return {1:P*P+P,2:P*P+1,0:P+1}[e%3]
s=x-2
ok=True
for b in [2,3,5,6,8,9,11,12,14,15]:
    C=cpe(q,b); al=alpha(q,b); be=beta(q,b); sig=sum(q**k for k in range(b)); D=q*q+q+1
    M=expand(x*cA*C - s*A*q**b - 2)          # main equation residual
    jdef=(x*cA - s*A - 2)/(q-1)              # j := E(A)/(q-1)
    II=expand((x*cA*be - jdef*q**b - 2*sig)*(q-1))
    I_=expand((s*A*be - jdef*C - 2*al)*(q-1))
    # expect II and I_ to be constant multiples of M
    r1=simplify(II/M); r2=simplify(I_/M)
    # Z relations: Z := x*cA*(q+1) - (2+j(q-1))*D ; and q^b Z = x cA E - 2D under main eq
    Z=x*cA*(q+1)-(x*cA-s*A)*D
    zr=simplify(expand(q**b*Z-(x*cA*Eq(q,b)-2*D))/M)
    print(b, r1, r2, zr)
