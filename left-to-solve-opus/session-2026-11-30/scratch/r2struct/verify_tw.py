from sympy import *
p,q,s=symbols('p q s')
def cpe(P,e):
    r=1; i=0
    while 3*i<e:
        k=e-3*i; r+=P**k-P**(k-1); i+=1
    return expand(r)
def al(P,e): return sum(P**k for k in range(e) if k%3==(e-1)%3)
def be(P,e): return sum(P**k for k in range(e) if k%3!=(e-1)%3)
for a,b in [(2,2),(3,2),(2,3),(3,3),(5,2),(5,3),(6,5),(8,9)]:
    Cp,Cq=cpe(p,a),cpe(q,b); Q=p**a*q**b; d=expand(Q-Cp*Cq)
    M=expand(s*d-2*(Cp*Cq-1))
    kp=2*al(p,a)-s*be(p,a); kq=2*al(q,b)-s*be(q,b)
    N1=p**a*al(p,a)*be(q,b)-al(q,b)*be(p,a); N2=q**b*al(q,b)*be(p,a)-al(p,a)*be(q,b)
    r1=cancel(expand(kp*d-2*(q-1)*N1)/M); r2=cancel(expand(kq*d-2*(p-1)*N2)/M)
    print((a,b), r1, r2)
