import sys
from base import cpe
from sympy import primerange, isprime
X=int(float(sys.argv[1]))
primes=[p for p in primerange(2,int(X**0.5)+2) if p%3==2]
res=[]; cnt=0
# DFS over squarefull Q with primes 2 mod 3, keep Q and c
def dfs(idx,Q,cQ):
    global cnt
    if Q>1:
        cnt+=1
        d=Q-cQ
        if (2*(Q-1))%d==0:
            res.append((Q,cQ,2*(Q-1)//d))
    for i in range(idx,len(primes)):
        p=primes[i]
        if Q*p*p>X: break
        pe=p*p; e=2
        while Q*pe<=X:
            dfs(i+1,Q*pe,cQ*cpe(p,e))
            pe*=p; e+=1
dfs(0,1,1)
print("count",cnt)
from sympy import factorint
for Q,cQ,N in res:
    f=factorint(Q)
    if len(f)>1 or True:
        pass
multi=[(Q,factorint(Q),N) for Q,cQ,N in res if len(factorint(Q))>1]
print("integral cases:",len(res),"multi-prime:",multi[:50])
single=[(Q,factorint(Q),N) for Q,cQ,N in res if len(factorint(Q))==1]
print("single non p^2:",[x for x in single if list(x[1].values())[0]!=2][:20])
