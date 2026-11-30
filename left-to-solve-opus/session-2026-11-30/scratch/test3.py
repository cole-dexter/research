import pickle,sys
from base import v
res=pickle.load(open('Q_1e12.pkl','rb'))
cnt1=0;cntfull=0;ex=[]
for Q,c,fac in res:
    ok1=all((3*c-2)%p==0 for p,e in fac)
    if ok1:
        cnt1+=1; ex.append(fac)
        okf=all((3*c-2)%(p**e)==0 for p,e in fac)
        if okf: cntfull+=1; print("full",Q,fac)
print(len(res),cnt1,cntfull)
print(ex[:40])
