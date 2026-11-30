from math import isqrt, gcd
from fractions import Fraction
def issq(x):
    if x<0: return None
    r=isqrt(x); return r if r*r==x else None
sols=[]; cand=0
for K in range(1,12):
    CK=3*(K-8)*(K*K-16*K+96)
    for w in range(1,K+1):
        if K%w: continue
        n=K//w
        if K!=8:
            bound=(w*abs(CK)+2*K)//(12-K)+1
            crange=range(7,bound+1)
        else:
            crange=range(7,200000)   # family; handled theoretically, sample check
        for c1 in crange:
            D1=(12-K)*c1-2*K
            Y=(c1+2)*(c1-8)+3*K
            if D1<=0: continue
            if (w*Y)%D1: continue
            g2=w*Y//D1
            g=issq(g2)
            if g is None or g<1: continue
            cand+=1
            if (c1*g)%w: continue
            s=c1*g//w
            num=n+2*s*s
            if num%(c1+2): continue
            pi=num//(c1+2)
            X=issq(s*s-4*pi)
            if X is None: continue
            if (s-X)%2: continue
            P=(s-X)//2; R=(s+X)//2
            if P<1 or R<=P: continue
            sols.append((K,w,c1,g,P,R))
print("candidates with g square:",cand)
print("PR solutions:",sols)
for (K,w,c1,g,P,R) in sols:
    p=1+g*P;q=1+g*R
    Q=p*p*q*q; d=Q-(p*p-p+1)*(q*q-q+1)
    k=2*(p+q)-P*R*w
    print(p,q,gcd(P,R),gcd(p-1,q-1)==g,k, k*d==2*(Q-1))
