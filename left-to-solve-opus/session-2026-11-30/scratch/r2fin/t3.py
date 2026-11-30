from lib import *
import random, math
random.seed(3)
# identity: w*Dq - N p^2 = N p^2 Eq/Y + Dq (N Ep c(q^b) - Dp F(Q))/(p X Y)
ok=True
for _ in range(3000):
    p,q=random.sample([5,11,17,23,29,41,47,53,59],2); a=random.choice([2,3,5,6,8,9]); b=random.choice([2,3,5,6,8,9])
    N=random.randrange(3,200,2); m=2*p-N
    X=p**(a-1); Y=q**(b-1); w=N*p*p-q*(m*(p+1)+2)
    FQ=F([(p,a),(q,b)],N)
    lhs=Fr(w*Dp(q)-N*p*p)
    rhs=Fr(N*p*p*Ep(q,b),Y)+Fr(Dp(q)*(N*Ep(p,a)*cpp(q,b)-Dp(p)*FQ),p*X*Y)
    ok&= lhs==rhs
    # symmetric version  w_q = N q^2 - p(m_q(q+1)+2) ; and the closed forms of w_p,w_q
    mq=2*q-N; wq=N*q*q-p*(mq*(q+1)+2)
    ok&= wq == (N-2)*p*(q+1)-m*q*q
    ok&= w == (N-2)*q*(p+1)-mq*p*p
print("identity",ok)
# exponent bound constants: worst case over p>=5 (p=5 mod 6 integer, not nec prime), N<=2p-1, q< N p^2/(p+3)
def amax(p):
    N=2*p-1; qmax=N*p*p/(p+3)
    # case I-2
    B2=2*N*(qmax**2+qmax+1)*(p*p+p)*qmax/p
    a2=1+math.floor(math.log(B2)/math.log(p)-1e-12)
    # case I-1: b<=6 and p^{a-1} < N Ep q^6
    B1=N*(p*p+p)*qmax**6
    a1=1+math.floor(math.log(B1)/math.log(p)-1e-12)
    return a1,a2
print([ (p,amax(p)) for p in [5,11,17,23,29,41,101,1001,10**5]])
# b<=6 check in case I-1: q^{b-1} < 2 N p^2 (q^2+q), with q>p
def bmax1(p):
    N=2*p-1; worst=0
    for q in [p+6, 2*p, p*p, N*p*p/(p+3)]:
        B=2*N*p*p*(q*q+q); worst=max(worst,1+math.floor(math.log(B)/math.log(q)))
    return worst
print([ (p,bmax1(p)) for p in [5,11,17,23,101,10**4]])
