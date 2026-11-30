import math
from base import cpe,Ep,Dp
from feas import y0
def scan(p,a,b):
    P=p**a;cP=cpe(p,a); y0p=y0(p,a)
    ok=[]
    t=0.02
    while True:
        q=int(p*math.exp(t)); t+=0.02
        if q>2*p*p: break
        R=q**b;cR=cpe(q,b)
        Q=P*R;d=Q-cP*cR
        k=2*(Q-1)/d
        if k>2*p-1: continue
        v=(k*cP-y0(q,b))/R
        w=(k*cR-y0p)/P
        if v>0.5 and w>0.5 and k>=9: ok.append(q/p)
    return ok
for p in [1009,10007]:
  print('p=',p)
  for a in range(3,31):
    if a%3==1: continue
    for b in range(2,31):
      if b%3==1 or (a+b)%2: continue
      ok=scan(p,a,b)
      if ok: print(' ',a,b,'q/p in [%.3g,%.3g]'%(min(ok),max(ok)))
