from fractions import Fraction as Fr
import math
from base import cpe,Ep,Dp
def y0(q,b):
    # canonical residue polynomial value of 2D/E mod q^b: truncated expansion (may be negative)
    R=q**b
    D=Dp(q);E=Ep(q,b)
    inv=pow(E,-1,R)
    r=(2*D*inv)%R
    # choose representative in (-R/2, R/2]
    if r>R//2: r-=R
    return r
def feasible(p,a,b,qs):
    out=[]
    P=p**a;cP=cpe(p,a)
    for q in qs:
        R=q**b;cR=cpe(q,b)
        Q=P*R;d=Q-cP*cR
        k=2*(Q-1)/d
        v=(k*cP-y0(q,b))/R
        w=(k*cR-y0(p,a))/P
        out.append((q,k,v,w))
    return out
if __name__=="__main__":
  p=10007
for a in [3,5,6,8,9]:
  for b in [2,3,5,6,8,9,11,12]:
    if (a+b)%2: continue
    qs=[int(p*math.exp(t)) for t in [x*0.05 for x in range(1, int(math.log(2*p)/0.05))]]
    res=feasible(p,a,b,qs)
    ok=[(q,round(k,2),round(v,3),round(w,3)) for (q,k,v,w) in res if v>0.5 and w>0.5 and k<=2*p-1 and k>=9]
    if ok:
        print(a,b,'q/p range',round(ok[0][0]/p,3),round(ok[-1][0]/p,3),'n',len(ok), ok[0], ok[-1])
    else:
        print(a,b,'infeasible')
