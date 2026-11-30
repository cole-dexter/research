from cf import c_pe
from sympy import primerange
cnt=0; hits=[]
for p in [5,11]:
    for q in [r for r in primerange(p+1,2*p*p-p) if r%6==5]:
        for b in [3,5,6,8,9]:
            Q=p**8*q**b; d=Q-c_pe(p,8)*c_pe(q,b); cnt+=1
            if (2*(Q-1))%d==0: hits.append((p,q,b,2*(Q-1)//d))
print("checked",cnt,"hits",hits)
# (6,6) sanity of the W-sum bound over the allowed window q in (p, (0.43 p^7)^(1/6))
for p in [5,11,17,23,101,1001]:
    qmax=(0.43*p**7)**(1/6)
    worst=0
    for q in [p+1, (p+qmax)/2, qmax]:
        x=2*p; Ep=p+1; Eq=q+1
        s=x*(q*q*Ep/p**6 + p*p*Eq/q**6 + Ep*Eq/(p**6*q**6))
        worst=max(worst,s)
    print("(6,6) p",p,"max W-sum bound",round(worst,4))
