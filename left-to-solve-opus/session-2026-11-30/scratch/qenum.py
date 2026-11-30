import sys
from sympy import primerange
from base import cpe, v
B=int(float(sys.argv[1]))
primes=[p for p in primerange(2,int(B**0.5)+2) if p%3==2]
res=[]
def rec(idx,Q,c,fac):
    if Q>1: res.append((Q,c,tuple(fac)))
    for j in range(idx,len(primes)):
        p=primes[j]
        if Q*p*p>B: break
        e=2; q=p*p
        while Q*q<=B:
            rec(j+1,Q*q,c*cpe(p,e),fac+[(p,e)])
            e+=1; q*=p
rec(0,1,1,[])
print(len(res))
import pickle
pickle.dump(res,open(f'Q_{sys.argv[1]}.pkl','wb'))
