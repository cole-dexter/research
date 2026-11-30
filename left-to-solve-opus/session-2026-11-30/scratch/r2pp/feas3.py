import math
from base import cpe,Ep,Dp
from feas import y0
def scan(p,a,b):
    P=p**a;cP=cpe(p,a); y0p=y0(p,a)
    ok=[]
    t=0.01
    while True:
        q=int(p*math.exp(t)); t+=0.01
        if q>2*p*p: break
        R=q**b;cR=cpe(q,b)
        Q=P*R;d=Q-cP*cR
        k=2*(Q-1)/d
        if k>2*p-1 or k<9: continue
        v=(k*cP-y0(q,b))/R
        w=(k*cR-y0p)/P
        T=Dp(p)*Dp(q)-p*p*q*q
        G=k*T-2*Dp(p)*Dp(q)
        if v>0.5 and w>0.5 and G>0.5: ok.append(q/p)
    return ok
import sys
for p in [101,1009,10007]:
  print('p=',p)
  for a in range(3,31):
    if a%3==1: continue
    for b in range(2,31):
      if b%3==1 or (a+b)%2: continue
      ok=scan(p,a,b)
      if ok: print(' ',a,b,'q/p in [%.3g,%.3g]'%(min(ok),max(ok)))
