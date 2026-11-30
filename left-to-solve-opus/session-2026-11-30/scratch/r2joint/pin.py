import sys
sys.path.insert(0,'.')
from base2 import c_pp
from fractions import Fraction as Fr
from sympy import primerange
def rt(x,b):
    if b%3==0: return 2+2*sum((-1)**k*x**k for k in range(2,b))
    return 2+2*sum((-1)**((k-1)//2)*x**k for k in range(1,b,2))
def y0(x,b): return (rt(x,b)*c_pp(x,b)-2)//x**b
a,b=int(sys.argv[1]),int(sys.argv[2])
P=int(sys.argv[3])
worst=0;rows=[]
for p in [p for p in primerange(5,P) if p%6==5]:
    u=p**a;cu=c_pp(p,a)
    for q in [q for q in primerange(p+1,2*p*p) if q%6==5]:
        v=q**b;cv=c_pp(q,b);Q=u*v;d=Q-cu*cv
        X=Fr(2*(Q-1),d)
        if X>2*p-1 or X<9: continue
        s=X-2
        k=(X*cu-rt(q,b))/v; kp=(X*cv-rt(p,a))/u
        if k<1 or kp<1: continue
        L=s*(p*p+p+1)*(q*q+q+1)-X*p*p*q*q
        if L<1: continue
        m=2*p-X
        K=s*X-k*kp
        rows.append((p,q,float(m),float(k),float(kp),float(K)))
import math
for r in rows[:5]: print(r)
print(len(rows))
import collections
mx=collections.defaultdict(float)
for (p,q,m,k,kp,K) in rows:
    e=2*K+m**3
    mx[p]=max(mx[p],abs(e))
print(sorted(mx.items())[:10], sorted(mx.items())[-5:])
