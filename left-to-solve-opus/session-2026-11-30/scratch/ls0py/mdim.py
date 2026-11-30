import numpy as np, sys, itertools
from collections import deque
def rooted_level_seqs(n):
    # Beyer-Hedetniemi: generate all rooted trees with n nodes as level sequences
    L=list(range(n))  # path
    yield L[:]
    while True:
        p=max((i for i in range(n) if L[i]>1), default=-1)
        if p<0: return
        q=max(i for i in range(p) if L[i]==L[p]-1)
        for i in range(p,n):
            L[i]=L[i-(p-q)]
        yield L[:]
def edges_from_level(L):
    n=len(L); par=[-1]*n; stack=[]
    E=[]
    for i,l in enumerate(L):
        while len(stack)>l: stack.pop()
        if stack: E.append((stack[-1],i))
        stack.append(i)
    return E
def canon(n,E):
    adj=[[] for _ in range(n)]
    for a,b in E: adj[a].append(b); adj[b].append(a)
    # find centers
    deg=[len(x) for x in adj]; leaves=[v for v in range(n) if deg[v]<=1]; rem=n; removed=[False]*n
    while rem>2:
        nl=[]
        for v in leaves:
            removed[v]=True; rem-=1
            for u in adj[v]:
                if not removed[u]:
                    deg[u]-=1
                    if deg[u]==1: nl.append(u)
        leaves=nl
    centers=[v for v in range(n) if not removed[v]]
    def enc(v,p):
        return "("+"".join(sorted(enc(u,v) for u in adj[v] if u!=p))+")"
    return min(enc(c,-1) for c in centers), adj
def run(n):
    seen=set(); trees=[]
    for L in rooted_level_seqs(n):
        E=edges_from_level(L)
        c,adj=canon(n,E)
        if c not in seen: seen.add(c); trees.append(adj)
    subs=np.array(list(itertools.product([0,1],repeat=n)),dtype=np.int64)
    sizes=subs.sum(1)
    bad=[]; eq=0
    for adj in trees:
        D=np.zeros((n,n),dtype=np.int64)
        for s in range(n):
            dist=[-1]*n; dist[s]=0; dq=deque([s])
            while dq:
                x=dq.popleft()
                for y in adj[x]:
                    if dist[y]<0: dist[y]=dist[x]+1; dq.append(y)
            D[s]=dist
        diam=D.max()
        M=(n+1)**D
        keys=subs@M.T
        ks=np.sort(keys,axis=1)
        ok=(np.diff(ks,axis=1)!=0).all(1)
        if not ok.any(): continue
        md=sizes[ok].min()
        if md+diam>n+1: bad.append((md,diam,adj)); print("COUNTEREX",n,md,diam,adj)
        if md+diam==n+1: eq+=1
    print(n,len(trees),"bad",len(bad),"eq",eq); sys.stdout.flush()
for n in range(int(sys.argv[2]) if len(sys.argv)>2 else 4,int(sys.argv[1])+1): run(n)
