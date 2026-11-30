import sys,random; sys.path.insert(0,'.')
from base2 import c_pp
from rtlib import rt,y0
from fractions import Fraction as Fr
from sympy import primerange
random.seed(5)
pr=[p for p in primerange(5,3000) if p%6==5]
viol={'55':0,'53':0,'63':0}; cnt={'55':0,'53':0,'63':0}
def stuff(p,a,q,b):
    u=p**a;v=q**b;cu=c_pp(p,a);cv=c_pp(q,b);Q=u*v;d=Q-cu*cv
    X=Fr(2*(Q-1),d); s=X-2
    k=(X*cu-rt(q,b))/v; kp=(X*cv-rt(p,a))/u
    return X,s,k,kp,s*X-k*kp
for t in range(40000):
    p=random.choice(pr[:200]); q=random.choice([x for x in pr if x>p][:400] or [p+6])
    if q<=p: continue
    X,s,k,kp,K=stuff(p,5,q,5)
    if 9<=X<=2*p-1 and k>=5:
        cnt['55']+=1
        if not (-K<Fr(203,100)): viol['55']+=1
    X,s,k,kp,K=stuff(p,5,q,3)
    if 9<=X<=2*p-1 and k>=1 and kp>=5:
        cnt['53']+=1
        if not (Fr(-163,100)<K<Fr(637,100)): viol['53']+=1
print(cnt,viol)
# (6,3) p>=1000 samples with q in plausible range
c=0;v=0
for t in range(3000):
    p=random.choice([x for x in pr if x>1000])
    q=int(random.uniform(0.6,2.0)*p*p)|1
    X,s,k,kp,K=stuff(p,6,q,3)
    if not(9<=X<=2*p-1 and k>=1 and kp>=5): continue
    L=s*(p*p+p+1)*(q*q+q+1)-X*p*p*q*q
    if L<1: continue
    c+=1
    m=2*p-X
    if not (m<Fr(3004,1000)): v+=1
print('63 samples',c,'m-bound violations',v)
