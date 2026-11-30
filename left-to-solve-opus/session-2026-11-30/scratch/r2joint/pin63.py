import sys
sys.path.insert(0,'.')
from base2 import c_pp
from fractions import Fraction as Fr
from sympy import primerange
from rtlib import rt, y0
a,b=6,3
for p in [101,197,401]:
    u=p**a;cu=c_pp(p,a)
    out=[]
    for q in [q for q in primerange(p+1,2*p*p) if q%6==5]:
        v=q**b;cv=c_pp(q,b);Q=u*v;d=Q-cu*cv
        X=Fr(2*(Q-1),d)
        if X>2*p-1 or X<9: continue
        s=X-2
        k=(X*cu-rt(q,b))/v; kp=(X*cv-rt(p,a))/u
        if k<1 or kp<1: continue
        L=s*(p*p+p+1)*(q*q+q+1)-X*p*p*q*q
        if L<1: continue
        m=2*p-X; K=s*X-k*kp
        out.append((q,float(m),float(k),float(kp),float(K),float(2*K+m**3)))
    print(p,len(out),out[:2],out[-2:])
