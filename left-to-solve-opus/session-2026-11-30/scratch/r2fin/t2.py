# synthetic test of pinning lemma: for prime q, b>=2 (b%3!=1), choose X (=N c(A)) and F (=F(A)) integers with
# q^b F = 2 + X*delta(q^b), F even >=2, X > 2q+2 ; check q == floor(X/F) - [b==2]
from lib import *
import random
random.seed(7)
bad=0; tested=0
for q in [5,11,17,23,29,41,47,101,107]:
    for b in [2,3,5,6,8,9]:
        d=q**b-cpp(q,b)
        # X*d = q^b F - 2 ; solve X*d == -2 mod q^b
        inv=pow(d,-1,q**b)
        x0=(-2*inv)%(q**b)
        for t in range(0,40):
            X=x0+t*q**b
            Fv=(2+X*d)//q**b
            assert q**b*Fv==2+X*d
            if Fv<2 or Fv%2 or X<=2*q+2: continue
            tested+=1
            U=Fr(X,Fv)
            qq=int(U)-(1 if b==2 else 0)
            if qq!=q: bad+=1; print("bad",q,b,t,X,Fv,float(U))
print("tested",tested,"bad",bad)
