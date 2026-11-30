import pickle,sys
from sympy import isprime
from base import v
res=pickle.load(open('Q_1e12.pkl','rb'))
cnt=0; cntX=0
for Q,c,fac in res:
    if Q%2==0: continue
    p1=fac[0][0]
    for s in range(7,2*p1,6):
        if not isprime(s): continue
        X=s+2
        if all((X*c-2)%p==0 for p,e in fac):
            cnt+=1
            if (Q-1)%X==0:
                cntX+=1; print(Q,fac,s)
print(cnt,cntX)
