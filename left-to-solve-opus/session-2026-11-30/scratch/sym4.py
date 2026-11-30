from sympy import *
p,q,k,g,P,R,w=symbols('p q k g P R w')
Q=p**2*q**2; cp=p**2-p+1; cq=q**2-q+1
d=expand(Q-cp*cq); F=p**2+p*q+q**2+1
# identity: (2p+2) d - 2(Q-1) = 2(q-1)(p^3-q)
print(expand((2*p+2)*d-2*(Q-1)-2*(q-1)*(p**3-q)))
# identity: 2(p+q) d - 2(Q-1) = 2(p-1)(q-1)F
print(expand(2*(p+q)*d-2*(Q-1)-2*(p-1)*(q-1)*F))
# substitute p=1+gP, q=1+gR
sub={p:1+g*P,q:1+g*R}
G=g**2*P*R*(P+R)+3*g*P*R+P+R
print(expand(d.subs(sub)-g*G))
Fg=g**2*(P**2+P*R+R**2)+3*g*(P+R)+4
print(expand(F.subs(sub)-Fg))
# p^3-q = g*H
H=g**2*P**3+3*g*P**2+3*P-R
print(expand((p**3-q).subs(sub)-g*H))
# n G identity: with c1 = w s/g and w = 2gF/G : n = c1*pi - 2(s^2-pi)
s=P+R; pi=P*R
wv=2*g*Fg/G
c1=wv*s/g
n=c1*pi-2*(s**2-pi)
print(simplify(n*G-(6*g*pi**2+2*s*(3*pi-P**2-R**2))))
# check relation g^2 n = 6 g s + 8 - 3 w pi - c1
print(simplify(g**2*n-(6*g*s+8-3*wv*pi-c1)))
print(simplify(s*(g**2*n+c1-8)-g*(6*pi-3*n)))
# Step 8 relation
K=n*wv
print(simplify(g**2*((12-K)*c1-2*K)-wv*((c1+2)*(c1-8)+3*K)))
