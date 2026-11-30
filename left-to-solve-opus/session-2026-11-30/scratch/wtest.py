from math import gcd
import sys
N=int(sys.argv[1])
cnt=0
for p in range(3,N,2):
    for q in range(p+2,N,2):
        d=(p-1)*q*q+(p*p-p+1)*(q-1)
        g=gcd(p-1,q-1)
        F=p*p+p*q+q*q+1
        if (2*g*g*F)%d==0:
            # check also k integer
            Q=p*p*q*q
            kint=(2*(Q-1))%d==0
            cnt+=1
            if cnt<40: print(p,q,g,2*g*g*F//d,kint, p%3, q%3)
print(cnt)
