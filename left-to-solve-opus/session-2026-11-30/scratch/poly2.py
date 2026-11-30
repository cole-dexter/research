# formal: Q=p^2 q^2, c = (p^2-p+1)(q^2-q+1), any integers p<q
import sys
N=int(sys.argv[1])
res=[]
for p in range(2,N):
    A=p*p-p+1
    for q in range(p+1,N):
        Q=p*p*q*q; C=A*(q*q-q+1); d=Q-C
        if (2*(Q-1))%d==0:
            k=2*(Q-1)//d
            res.append((p,q,k))
for r in res[:60]: print(r)
print(len(res))
