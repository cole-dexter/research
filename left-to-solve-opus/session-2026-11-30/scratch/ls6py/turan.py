import random, sys, itertools
from math import comb
def good(n,k,lab):
    c=0
    for j in range(n):
        for i in range(j):
            for l in range(j+1,n):
                if lab[i][j]<lab[j][l]: c+=1
    return c
def local(n,k,iters,seed):
    random.seed(seed)
    lab=[[random.randrange(k) for _ in range(n)] for _ in range(n)]
    # delta for changing lab[a][b]: affects triples (i,a,b) with i<a: lab[i][a]<lab[a][b]; and (a,b,l): lab[a][b]<lab[b][l]
    cur=good(n,k,lab)
    for it in range(iters):
        a=random.randrange(n-1); b=random.randrange(a+1,n)
        old=lab[a][b]; new=random.randrange(k)
        if new==old: continue
        d=0
        for i in range(a):
            d+= (lab[i][a]<new)-(lab[i][a]<old)
        for l in range(b+1,n):
            d+= (new<lab[b][l])-(old<lab[b][l])
        if d>=0:
            lab[a][b]=new; cur+=d
    return cur
for k in [2,3]:
    for n in [12,20,30]:
        best=max(local(n,k,200000,s) for s in range(3))
        print(k,n,best,best/comb(n,3), 1-1/((k+1)**2//4))
