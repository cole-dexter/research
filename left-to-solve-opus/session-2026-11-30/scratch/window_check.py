# sanity check of window claim: for Q = Q'*q^f, with rational X := 2(Q-1)/delta(Q), R = X c(Q')/D(Q') satisfies q in (R-2, R+1)
import pickle, random
from fractions import Fraction as F
from base import cpe
res=pickle.load(open('Q_1e12.pkl','rb'))
random.seed(1)
bad=0; tot=0
for Q,c,fac in random.sample(res,20000):
    if len(fac)<2: continue
    # last prime power
    q,f=fac[-1]; qq=q**f
    Qp=Q//qq; cp=c//cpe(q,f)
    d=Q-c
    X=F(2*(Q-1),d); s=X-2
    D=X*cp-s*Qp
    R=X*cp/D
    tot+=1
    if not (R-2<q<R+1): bad+=1; print("BAD",fac,float(R))
print(tot,bad)
