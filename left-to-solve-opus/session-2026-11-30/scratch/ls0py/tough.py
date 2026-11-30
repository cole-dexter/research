import itertools, sys
from fractions import Fraction
def comps(n,adj,mask):
    # number of components of induced graph on vertices in mask
    seen=0; c=0
    rest=mask
    while rest:
        v=(rest&-rest).bit_length()-1
        c+=1
        stack=1<<v; comp=0
        while stack:
            u=(stack&-stack).bit_length()-1
            stack&=~(1<<u)
            if comp>>u&1: continue
            comp|=1<<u
            stack|=adj[u]&mask&~comp
        rest&=~comp
    return c
def toughness(n,adj):
    full=(1<<n)-1
    best=None; att=False
    for S in range(1<<n):
        c=comps(n,adj,full&~S)
        if c>=2:
            r=Fraction(bin(S).count('1'),c)
            if best is None or r<best: best=r
    return best
def is_min_tough(n,adj,edges):
    t=toughness(n,adj)
    if t is None or t<=1: return False,t
    for (a,b) in edges:
        adj2=adj[:]; adj2[a]&=~(1<<b); adj2[b]&=~(1<<a)
        t2=toughness(n,adj2)
        if t2 is not None and t2>=t: return False,t
    return True,t
def canon(n,adj):
    # cheap invariant-based canonical: try all perms for n<=7 else WL hash
    if n<=7:
        best=None
        for p in itertools.permutations(range(n)):
            e=tuple(sorted(tuple(sorted((p[a],p[b]))) for a in range(n) for b in range(a+1,n) if adj[a]>>b&1))
            if best is None or e<best: best=e
        return best
    cols=[bin(adj[v]).count('1') for v in range(n)]
    for _ in range(4):
        cols=[hash((cols[v],tuple(sorted(cols[u] for u in range(n) if adj[v]>>u&1)))) for v in range(n)]
    return tuple(sorted(cols))
def cliques(n,adj):
    res=[0]
    def rec(start,cl):
        for v in range(start,n):
            if all(adj[v]>>u&1 for u in range(n) if cl>>u&1):
                res.append(cl|1<<v); rec(v+1,cl|1<<v)
    rec(0,0); return res
level={canon(1,[0]):[0]}
N=int(sys.argv[1])
for n in range(2,N+1):
    new={}
    for adj in level.values():
        for cl in cliques(n-1,adj):
            adj2=adj[:]+[cl]
            for u in range(n-1):
                if cl>>u&1: adj2[u]|=1<<(n-1)
            key=canon(n,adj2)
            if key not in new: new[key]=adj2
    level=new
    cnt=0
    for adj in level.values():
        if adj!=[(1<<n)-1-(1<<v) for v in range(n)]:
            edges=[(a,b) for a in range(n) for b in range(a+1,n) if adj[a]>>b&1]
            ok,t=is_min_tough(n,adj,edges)
            if ok: print("COUNTEREX",n,t,edges); cnt+=1
    print(n,len(level),"found",cnt); sys.stdout.flush()
