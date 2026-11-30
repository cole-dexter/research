# Verification of every identity / inequality used in the write-up (exact integer/rational arithmetic).
from lib import *
import random, math
random.seed(11)
PR=[5,11,17,23,29,41,47,53,59,71,83,89,101]
ok={}
# (1) closed form, delta, F formulas, D_p F(p^e) = (m(p+1)+2) p^e + N E
o=True
for p in [2]+PR:
    for e in range(1,30):
        o&= Dp(p)*cpp(p,e)==p**(e+2)+Ep(p,e)
        if e>=2:
            o&= p**e-cpp(p,e)==p**(e-1)-cprime(p,e)
            o&= 1<=cprime(p,e)<=max(1,p**(e-3))
            for N in range(3,300,6):
                m=2*p-N; Fv=F([(p,e)],N)
                o&= Fv==p**(e-1)*m+N*cprime(p,e)
                o&= Dp(p)*Fv==(m*(p+1)+2)*p**e+N*Ep(p,e)
ok['closed forms']=o
# (2) splitting identities
o=True
for _ in range(4000):
    k=random.randint(2,5); S=random.sample(PR,k); fac=[(x,random.choice([2,3,5,6,8,9])) for x in S]
    j=random.randint(1,k-1); u=fac[:j]; v=fac[j:]; N=random.randrange(3,400,2); s=N-2
    o&= val(u)*F(v,N)==F(fac,N)+N*cQ(v)*delta(u)
    o&= F(u,N)*F(v,N)==2*F(fac,N)+N*s*delta(u)*delta(v)
ok['splitting']=o
# (3) two-prime identity  p w X Y = N p^3 X c(q^{b-3}) + N E_p c(q^b) - D_p F(Q), w = N p^2 - q(m(p+1)+2) = s q (p+1) - m_q p^2
o=True
for _ in range(4000):
    p,q=random.sample(PR,2); a=random.choice([2,3,5,6,8,9,11]); b=random.choice([2,3,5,6,8,9,11])
    N=random.randrange(3,400,2); s=N-2; m=2*p-N; mq=2*q-N
    X=p**(a-1); Y=q**(b-1); w=N*p*p-q*(m*(p+1)+2)
    o&= w==s*q*(p+1)-mq*p*p
    o&= p*w*X*Y==N*p**3*X*cprime(q,b)+N*Ep(p,a)*cpp(q,b)-Dp(p)*F([(p,a),(q,b)],N)
    # exponent formula: D_q (N c(A) c(q^b) - s A q^b - 2) = q^b (N c(A) q^2 - s A D_q) + N c(A) E_b - 2 D_q
    A=p**a; cA=cpp(p,a)
    o&= Dp(q)*(N*cA*cpp(q,b)-s*A*q**b-2)==q**b*(N*cA*q*q-s*A*Dp(q))+N*cA*Ep(q,b)-2*Dp(q)
ok['two-prime identities']=o
# (4) mod-3 lemma: N*prod_J c(u)*prod_I p^2 != s*prod_J u*prod_I D  (3|N, 3∤s)
o=True
for _ in range(3000):
    k=random.randint(1,6); S=random.sample([2]+PR,k)
    J=[(x,random.choice([2,3,4,5,6,7,8])) for x in S[:random.randint(0,k)]]
    I=[x for x in S if x not in [y for y,_ in J]]
    N=random.choice([3,9,15,21,33,39,45,63]); s=N-2
    L=N; R=s
    for x,e in J: L*=cpp(x,e); R*=x**e
    for x in I: L*=x*x; R*=Dp(x)
    o&= (L%3==0) and (R%3!=0)
ok['mod3']=o
print(ok)
