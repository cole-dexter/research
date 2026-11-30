from fractions import Fraction as Fr
from sympy import primerange
def E(x,e): return x*x+1 if e%3==2 else x+1
surv={}
for p in primerange(5,400):
    if p%6!=5: continue
    kmax=2*p-1
    for q in primerange(p+1,2*p*p-p):
        if q%6!=5: continue
        for a in range(3,41):
            if a%3==1: continue
            P=p**a
            for b in range(2,41):
                if b%3==1 or (a+b)%2: continue
                R=q**b
                # G>=1 necessary condition
                if not (kmax*(p*p*E(q,b)*P + q*q*E(p,a)*R + E(p,a)*E(q,b)) > P*R): continue
                # v>=1, w>=1 necessary conditions
                if not (3*P < 5*(kmax*R+2)): continue
                if not ((q-2)*R < q*(kmax*P+2)): continue
                surv.setdefault((a,b),set()).add(p)
for k in sorted(surv): print(k, 'p values:', sorted(surv[k])[:12], '... count',len(surv[k]))
