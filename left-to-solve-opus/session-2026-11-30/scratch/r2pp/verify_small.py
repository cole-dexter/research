from base import cpe
from sympy import isprime, primerange
def check(p,q,a,b):
    P=p**a;R=q**b;Q=P*R;d=Q-cpe(p,a)*cpe(q,b)
    return (2*(Q-1))%d==0, (2*(Q-1))//d if (2*(Q-1))%d==0 else None
# (5,3) at p=5,q=29
print('(5,3) p=5 q=29:',check(5,29,5,3))
hits=[]
cnt=0
for p in [5,11]:
    for q in primerange(p+1,2*p*p-p):
        if q%6!=5: continue
        for a in range(3,41):
            if a%3==1: continue
            for b in range(2,41):
                if b%3==1 or (a+b)%2: continue
                cnt+=1
                ok,k=check(p,q,a,b)
                if ok: hits.append((p,q,a,b,k))
print('checked',cnt,'hits',hits)
