from base import cpe
from fractions import Fraction as Fr
from math import gcd
import random
ps=[2,5,11,17,23,29,41,47,53,59,71,83,89,101]
# L1
for p in ps:
    for e in range(1,25):
        c=cpe(p,e); pe=p**e
        assert (c-1)%(p-1)==0
        assert c%p == (0 if e%3==1 else 1%p) or p==2 and (c%2== (0 if e%3==1 else 1))
        if e>=2:
            eps=c-pe+p**(e-1)
            assert 1<=eps<=p**(e-2)
            if e>=3: assert eps<=p**(e-3)
            r=Fr(c,pe); assert 1-Fr(1,p) < r <= 1-Fr(1,p)+Fr(1,p*p)
            assert r> Fr(p*p,p*p+p+1)
            d=pe-c; assert d%(p-1)==0 and d==p**(e-1)-eps
print("L1 ok")
# L2 identity: F(AB)=A F(B) - N delta(A) c(B) for N arbitrary
def F(N,n,c): return N*c-(N-2)*n
for _ in range(2000):
    N=random.randint(1,100)
    p,q=random.sample(ps,2); a=random.randint(2,6); b=random.randint(2,6)
    A=p**a;B=q**b; cA=cpe(p,a); cB=cpe(q,b)
    assert F(N,A*B,cA*cB)==A*F(N,B,cB)-N*(A-cA)*cB
print("L2 ok")
# L4, p=2: c(2^e) for e=3m+1 equals (8^(m+1)+6)/7 ; F(2^e)=2 iff N=5,e=4
for m in range(1,15):
    e=3*m+1; assert cpe(2,e)==(8**(m+1)+6)//7
for e in range(2,40):
    for N in range(1,200):
        if F(N,2**e,cpe(2,e))==2: print("2-power solution",e,N)
# L5(iii): F(p^e)>0 => N<=2p+1, and e>=3 => N<=2p-1 (p>=5, N odd)
for p in ps[1:]:
    for e in range(2,12):
        Nmax=max(N for N in range(1,4*p,2) if F(N,p**e,cpe(p,e))>0)
        assert Nmax <= (2*p+1 if e==2 else 2*p-1), (p,e,Nmax)
print("L5iii ok")
# (2,2) identities
for p in range(2,60):
  for q in range(2,60):
    c=(p*p-p+1)*(q*q-q+1); Q=p*p*q*q; d=Q-c
    assert d==(p-1)*q*q+(q-1)*(p*p-p+1)==(p-1)*(q-1)*(p+q)+p*q-1
    assert (2*p+2)*d-2*(Q-1)==2*(q-1)*(p**3-q)
    g=gcd(p-1,q-1); assert d%g==0
    T=d//g; a=(p-1)//g; b=(q-1)//g
    assert T==a*q*q+b*(p*p-p+1)==b*p*p+a*(q*q-q+1)
print("(2,2) identities ok")
