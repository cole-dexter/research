import pickle,sys
from base import v
res=pickle.load(open('Q_1e12.pkl','rb'))
cntA=0;cntB=0;cntAB=0;cntInt=0
exA=[];exAB=[]
for Q,c,fac in res:
    d=Q-c
    A = v(d,2)==v(Q-1,2)+1
    Bc = v(Q-1,3)>v(d,3)
    if A: cntA+=1; exA.append((Q,fac))
    if Bc: cntB+=1
    if A and Bc: cntAB+=1; exAB.append((Q,fac))
    if (2*(Q-1))%d==0: cntInt+=1; (print("int",Q,fac,2*(Q-1)//d) if len(fac)>1 or fac[0][1]!=2 else None)
print(len(res),cntA,cntB,cntAB)
print(exA[:30])
print(exAB[:30])
