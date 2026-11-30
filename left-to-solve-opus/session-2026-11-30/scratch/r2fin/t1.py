from lib import *
import random
random.seed(1)
ok=True
# closed form and delta formula, F formula
for p in [2,5,11,17,23,29,41]:
    for e in range(1,25):
        ok &= Dp(p)*cpp(p,e) == p**(e+2)+Ep(p,e)
        if e>=2:
            ok &= p**e-cpp(p,e) == p**(e-1)-cprime(p,e)
            for N in [3,9,15,21,33]:
                m=2*p-N
                ok &= F([(p,e)],N) == p**(e-1)*m + N*cprime(p,e)
        if e>=3: ok &= cpp(p,e)==(p-1)*p**(e-1)+cpp(p,e-3)
print("closed forms",ok)
# splitting identity
ok=True
P=[5,11,17,23,29,41,47,53]
for _ in range(3000):
    k=random.randint(2,5); S=random.sample(P,k); fac=[(x,random.choice([2,3,5,6,8])) for x in S]
    j=random.randint(1,k-1); u=fac[:j]; v=fac[j:]
    N=random.randrange(3,200,2); s=N-2
    ok &= F(u,N)*F(v,N) == 2*F(fac,N) + N*s*delta(u)*delta(v)
print("splitting",ok)
# two-prime identity (**') residual proportional to F(Q)-2 ?
res=set()
for _ in range(2000):
    p,q=random.sample(P,2); a=random.choice([2,3,5,6,8,9]); b=random.choice([2,3,5,6,8,9])
    N=random.randrange(3,200,2); s=N-2; m=2*p-N
    X=p**(a-1); Y=q**(b-1)
    w=N*p*p-q*(m*(p+1)+2)
    lhs=p*w*X*Y
    rhs=N*p**3*X*cprime(q,b)+N*Ep(p,a)*cpp(q,b)-2*Dp(p)
    FQ=F([(p,a),(q,b)],N)
    # guess: lhs-rhs = -(FQ-2)*Dp*?/...
    diff=lhs-rhs
    if FQ!=2:
        res.add(Fr(diff,FQ-2)/Fr(Dp(p)*Dp(q),1) if True else None)
print(list(res)[:5], len(res))
