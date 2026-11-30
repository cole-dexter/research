# positive control: same pinned logic, but integer base p, any N in (p, 2p+3), no mod-6 or primality filter,
# should rediscover the formal family Q = p^2 * (p^3)^2 with N = 2p+2
from lib import cpp
hits=[]
for p in range(3,60):
    for N in range(p+1,2*p+3):
        s=N-2
        for a in [2,3,5,6,8,9]:
            A=p**a; cA=cpp(p,a); X=N*cA; Fa=X-s*A
            if Fa<=0: continue
            U=X//Fa
            for q in (U,U-1):
                if q<=p: continue
                q2=q*q; Dq=q2+q+1; Gam=s*A*Dq-X*q2
                if Gam<=0: continue
                for E,cls in ((q2+1,2),(q+1,0)):
                    num=X*E-2*Dq
                    if num%Gam: continue
                    v=num//Gam; b=0
                    while v%q==0: v//=q; b+=1
                    if v!=1 or b<2 or b%3!=cls: continue
                    if N*cA*cpp(q,b)==s*A*q**b+2: hits.append((p,a,q,b,N))
print(hits[:40], len(hits))
