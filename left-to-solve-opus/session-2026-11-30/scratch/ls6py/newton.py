from itertools import combinations
from math import comb
from functools import lru_cache
# chernAtOne k d = e_k of linear forms (i + (d-i) X), i=0..d ; as poly in X
def polymul(a,b):
    r=[0]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b):
            r[i+j]+=x*y
    return r
@lru_cache(None)
def chern(k,d):
    # elementary symmetric via DP over factors
    # E[m] = poly
    E=[[1]]+[[0]]*k
    for i in range(d+1):
        f=[i, d-i]
        for m in range(min(k,i+1),0,-1):
            prev=E[m-1]
            add=polymul(prev,f)
            cur=E[m]
            n=max(len(cur),len(add))
            E[m]=[(cur[t] if t<len(cur) else 0)+(add[t] if t<len(add) else 0) for t in range(n)]
    return tuple(E[k])
def coeff(p,j): return p[j] if 0<=j<len(p) else 0
def schur(k,j,d):
    p=chern(k,d)
    return coeff(p,j)-(0 if j==0 else coeff(p,j-1))
def B(k,j,N):
    return sum((-1)**(N-d)*comb(N,d)*schur(k,j,d) for d in range(N+1))
bad=[]
for k in range(0,9):
    for j in range(0,k//2+1):
        Bs=[B(k,j,N) for N in range(0,40)]
        if any(b<0 for b in Bs): bad.append(('neg',k,j,[ (N,b) for N,b in enumerate(Bs) if b<0][:3]))
        for N in range(0,38):
            if Bs[N]*Bs[N+2] > Bs[N+1]**2: bad.append(('lc',k,j,N,Bs[N],Bs[N+1],Bs[N+2]))
        nz=[N for N,b in enumerate(Bs) if b!=0]
        if nz and any(Bs[N]==0 for N in range(nz[0],nz[-1])): bad.append(('gap',k,j))
        print(k,j,Bs[:12])
print(bad[:20])
