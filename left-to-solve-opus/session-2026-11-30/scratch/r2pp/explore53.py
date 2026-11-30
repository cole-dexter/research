from fractions import Fraction as Fr
from base import cpe
from feas import y0
import math
def inv(p,q,a,b):
    P=p**a;R=q**b;cP=cpe(p,a);cR=cpe(q,b)
    Q=P*R;d=Q-cP*cR
    k=Fr(2*(Q-1),d)
    v=(k*cP-y0(q,b))/R; w=(k*cR-y0(p,a))/P
    return k,v,w
p=1000003
print('p',p)
for t in [1.3,1.4,1.5,1.6,1.7,1.8,1.9,1.95,2.0]:
    q=int(p**t)
    if q>2*p*p: q=2*p*p-p-2
    k,v,w=inv(p,q,5,3)
    m=2*p+2-k; s=k-2
    H=k*s-v*w
    J1=4*v-(m-2)**3
    print('t=%.2f q=%d m=%.4f v=%.4f w=%.4f H=%.4f J1=%.4f'%(t,q,float(m),float(v),float(w),float(H),float(J1)))
