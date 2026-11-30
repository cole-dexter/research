import random, math
from fractions import Fraction as F
from base import cpe, brute_c
from sympy import primerange
P=[p for p in primerange(2,200) if p%3==2]
def alpha(p,e): return sum(p**k for k in range(e) if k%3==(e-1)%3)
def beta(p,e):  return sum(p**k for k in range(e) if k%3!=(e-1)%3)
def eps(p,e):   return {1:p*p+p,2:p*p+1,0:p+1}[e%3]
ok=True
for p in P:
    for e in range(1,13):
        q=p**e; c=cpe(p,e)
        # closed form
        ok &= (p*p+p+1)*c == p**(e+2)+eps(p,e)
        # alpha/beta
        ok &= c==1+(p-1)*alpha(p,e) and q-c==(p-1)*beta(p,e)
        # bounds
        r=F(c,q)
        ok &= F(p*p,p*p+p+1)<r<=1-F(1,p)+F(1,p*p) and r>1-F(1,p)
        # c mod p
        ok &= (c%p==0) == (e%3==1)
        if p>2: ok &= (c%2==1)
print("prime power facts:",ok)
# multiplicativity / CRT check with brute force for small Q
for Q in [4*25,25*121,8*25,16*121,125*4]:
    from sympy import factorint
    c=1
    for p,e in factorint(Q).items(): c*=cpe(p,e)
    assert c==brute_c(Q)
print("multiplicativity ok")
# splitting identity E(nn')=E(n)c(n')+E(n')-s(n-1)delta(n') for arbitrary s (X=s+2)
def E(n,c,s): return (s+2)*c-s*n-2
random.seed(0)
ok2=True
for _ in range(20000):
    s=random.randint(-50,50)
    p1,p2=random.sample(P,2); e1=random.randint(1,6); e2=random.randint(1,6)
    n,cn=p1**e1,cpe(p1,e1); m,cm=p2**e2,cpe(p2,e2)
    ok2 &= E(n*m,cn*cm,s)==E(n,cn,s)*cm+E(m,cm,s)-s*(n-1)*(m-cm)
    # R4-type identity: E(nq)-E(n)c(q) = 2a(q) - s n delta(q)
    ok2 &= E(n*m,cn*cm,s)-E(n,cn,s)*cm == 2*(cm-1)-s*n*(m-cm)
    # and = -(p-1)*(s n beta - 2 alpha) for q=m
    ok2 &= E(n*m,cn*cm,s)-E(n,cn,s)*cm == -(p2-1)*(s*n*beta(p2,e2)-2*alpha(p2,e2))
print("splitting identities:",ok2)
