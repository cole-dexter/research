import math
from fractions import Fraction as Fr
from base import cpe,Ep,Dp
from feas import y0
def scan(p,a,b,step=0.01):
    P=p**a;cP=cpe(p,a); y0p=y0(p,a)
    ok=[]
    t=step
    while True:
        q=int(p*math.exp(t)); t+=step
        if q>2*p*p: break
        R=q**b;cR=cpe(q,b)
        Q=P*R;d=Q-cP*cR
        k=Fr(2*(Q-1),d)
        if k>2*p-1 or k<9: continue
        v=(k*cP-y0(q,b))/R
        w=(k*cR-y0p)/P
        T=Dp(p)*Dp(q)-p*p*q*q
        G=k*T-2*Dp(p)*Dp(q)
        if v>Fr(1,2) and w>Fr(1,2) and G>Fr(1,2): ok.append(q/p)
    return ok
for p in [101,1009,10007,100003]:
  print('p=',p)
  for a in range(3,31):
    if a%3==1: continue
    for b in range(2,31):
      if b%3==1 or (a+b)%2: continue
      ok=scan(p,a,b)
      if ok: print(' ',a,b,'q/p in [%.3g,%.3g]'%(min(ok),max(ok)))
