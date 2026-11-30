from lib import *
import random
random.seed(5)
PR=[5,11,17,23,29,41,47,53,59,71,83,89,101,107,113]
viol=0; tested=0; lpos=0; gapviol=0
for _ in range(200000):
    k=random.randint(1,4); S=random.sample(PR,k)
    fac=[(x,random.choice([2,3,5,6,8,9,11,12])) for x in S]
    N=random.choice([9,15,21,33,39,45,63,75,81,99,105,111,129,135,141]); s=N-2
    B=val(fac); Fv=N*cQ(fac)-s*B
    L=N; R=s
    for x,e in fac: L*=x*x; R*=Dp(x)
    L-=R
    if Fv<=0: continue
    tested+=1
    if L>0:
        lpos+=1
        prodD=1
        for x,e in fac: prodD*=Dp(x)
        # gap claim: F(B)/(N B) >= L/(N prodD)  <=> F(B)*prodD >= L*B
        if Fv*prodD < L*B: gapviol+=1
    else:
        M=N
        for x,e in fac: M*=x*x
        if not min(x**e for x,e in fac) < 3*k*M: viol+=1
print("tested",tested,"Lpos",lpos,"gap violations",gapviol,"min-u violations",viol)
