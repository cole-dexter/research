from lib import *
import random
random.seed(9)
PR=[5,11,17,23,29,41,47,53,59,71,83,89,101,107,113,131,137,149]
viol=0; tested=0
for _ in range(300000):
    k=random.randint(2,7); S=random.sample(PR,k)
    fac=[(x,random.choice([2,2,2,3,3,5])) for x in S]
    N=random.choice([9,15,21,33,39,45]); s=N-2
    B=val(fac); Fv=N*cQ(fac)-s*B
    L=N; R=s
    for x,e in fac: L*=x*x; R*=Dp(x)
    L-=R
    if Fv<=0 or L>=0: continue
    tested+=1
    M=N
    for x,e in fac: M*=x*x
    if not min(x**e for x,e in fac) < 3*k*M: viol+=1
print("L<0 & F>0 tested",tested,"violations",viol)
