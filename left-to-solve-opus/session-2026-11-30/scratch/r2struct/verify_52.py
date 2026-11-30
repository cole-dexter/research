from sympy import *
p,q,x=symbols('p q x')
def cpe(P,e):
    s=1; i=0
    while 3*i<e:
        k=e-3*i; s+=P**k-P**(k-1); i+=1
    return expand(s)
Cp=cpe(p,5); Cq=cpe(q,2); dp=expand(p**5-Cp)
d=expand(p**5*q**2-Cp*Cq)
Nm=expand(2*p*Cp*(q-1)-2*p*(p**2-p+1)*q**2+2)
print("2p*d-2(Q-1) == Nm:", expand(2*p*d-2*(p**5*q**2-1)-Nm)==0)
G=expand(2*p*(p**2-p+1)+dp); print("G=",G)
print("Nm - d == (2p-1)Cp(q-1)+2 - G q^2 :", expand(Nm-d-((2*p-1)*Cp*(q-1)+2-G*q**2))==0)
y0=p**5-2*p**3+2*p+2
print("Cp*y0 mod p^5:", expand(Cp*y0).as_poly(p).all_coeffs()[::-1][:5])
K=expand(4*p**5+y0); print("K=",K)
