import pickle,sys
from base import v
res=pickle.load(open('Q_1e12.pkl','rb'))
odd=[(Q,c,f) for Q,c,f in res if Q%2]
print(len(odd))
cA=0;ex=[]
for Q,c,fac in odd:
    d=Q-c
    if v(d,2)==v(Q-1,2)+1:
        cA+=1; ex.append(fac)
print(cA, ex[:20])
# also check X odd only (Q-1)/delta... condition v2(d)>=v2(Q-1)+1
cnt=0
for Q,c,fac in odd:
    d=Q-c
    if v(d,2)>v(Q-1,2): cnt+=1
print("v2(d)>v2(Q-1):",cnt)
