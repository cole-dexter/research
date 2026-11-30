# find admissible Q (2|Q pattern as DFS assumes: v2 = 1 mod 3 >= 4 if even; odd exps != 1 mod 3) with small K=3c(Q)-Q>0
from dfs7 import cpe
from sympy import primerange
import itertools, sys
P=[p for p in primerange(2,400) if p%3==2]
LIM=10**22
res=[]
def allowed(p):
    if p==2: return [4,7,10,13,16]
    return [e for e in range(2,40) if e%3!=1]
def rec(i,Q,c,fac):
    if len(fac)>=2:
        K=3*c-Q
        if 0<K<=2000: res.append((K,dict(fac),Q))
    for j in range(i,len(P)):
        p=P[j]
        if Q*p*p>LIM: break
        for e in allowed(p):
            if Q*p**e>LIM: break
            fac[p]=e; rec(j+1,Q*p**e,c*cpe(p,e),fac); del fac[p]
rec(0,1,1,{})
res.sort()
print(len(res))
for r in res[:40]: print(r)
import pickle; pickle.dump(res,open('smallK.pkl','wb'))
