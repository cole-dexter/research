from base import c_pe
from sympy import primerange
import sys
N=int(sys.argv[1]); E=int(sys.argv[2])
P=[p for p in primerange(2,N) if p%3==2]
cp={(p,e):c_pe(p,e) for p in P for e in range(2,E+1)}
cnt=0
for i,p in enumerate(P):
    for q in P[i+1:]:
        for a in range(2,E+1):
            pa=p**a; ca=cp[(p,a)]
            for b in range(2,E+1):
                Q=pa*q**b; C=ca*cp[(q,b)]
                d=Q-C
                if (2*(Q-1))%d==0:
                    print(p,a,q,b,2*(Q-1)//d)
                    cnt+=1
print("done",cnt)
