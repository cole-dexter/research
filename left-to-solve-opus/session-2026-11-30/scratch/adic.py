import sys
from base import cpe
from sympy import primerange, factorint
X=int(float(sys.argv[1]))
primes=[p for p in primerange(2,int(X**0.5)+2) if p%3==2]
def v(n,p):
    k=0
    while n%p==0: n//=p;k+=1
    return k
stats={}
ex=[]
def dfs(idx,Q,cQ,nf):
    if Q>1:
        d=Q-cQ
        c2 = v(d,2)==v(Q-1,2)+1 if Q%2 else None
        c3 = v(Q-1,3)>=1+v(d,3)
        key=(Q%2, c2, c3)
        stats[key]=stats.get(key,0)+1
        if c2 and c3 and nf>=2 and len(ex)<10: ex.append((Q,factorint(Q)))
    for i in range(idx,len(primes)):
        p=primes[i]
        if Q*p*p>X: break
        pe=p*p; e=2
        while Q*pe<=X:
            dfs(i+1,Q*pe,cQ*cpe(p,e),nf+1)
            pe*=p; e+=1
dfs(0,1,1,0)
print(stats); print(ex)
