# size-feasibility of omega=2 patterns (a>=3 at smaller prime p<q), using real X=2(Q-1)/delta(Q)
import sys
from fractions import Fraction as Fr
from sympy import primerange
sys.path.insert(0,'.')
from base2 import c_pp
def rt(x,b):
    # canonical residue r~_b(x)
    if b%3==0:
        return 2+2*sum((-1)**k*x**k for k in range(2,b))
    else:
        return 2+2*sum((-1)**((k-1)//2)*x**k for k in range(1,b,2))
pr=[p for p in primerange(5,400) if p%6==5]
from collections import Counter
feas=Counter(); ex={}
for p in pr:
    for a in (3,5,6,8,9,11,12):
        u=p**a; cu=c_pp(p,a); du=u-cu
        for q in [q for q in primerange(p+1,2*p*p) if q%6==5]:
            for b in (2,3,5,6,8,9):
                v=q**b; cv=c_pp(q,b)
                Q=u*v; d=Q-cu*cv
                X=2*(Q-1)/d
                if X>2*p-1+0.5 or X<8.5: continue
                k=(X*cu-rt(q,b))/v; kp=(X*cv-rt(p,a))/u
                if k<0.999 or kp<0.999: continue
                Xf=Fr(2*(Q-1),d); s=Xf-2; Dp=p*p+p+1; Dq=q*q+q+1
                L=s*Dp*Dq-Xf*p*p*q*q
                if L<Fr(999,1000): continue
                feas[(a,b)]+=1
                if (a,b) not in ex: ex[(a,b)]=(p,q,round(X,3),round(k,3),round(kp,3))
for key in sorted(feas): print(key,feas[key],ex[key])
