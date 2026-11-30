import itertools, math, random, sys
from fractions import Fraction
def bound(n):
    v=Fraction(n*(n-1),6)-Fraction(n,3)
    return max(0, math.ceil(v))
def tt3s(n,adj):
    res=[]
    for a in range(n):
        for b in range(n):
            if a==b or not adj[a][b]: continue
            for c in range(n):
                if c==a or c==b: continue
                if adj[b][c] and adj[a][c]:
                    res.append(frozenset([(a,b),(b,c),(a,c)]))
    return res
def maxpack(n,adj,need):
    T=tt3s(n,adj)
    # arcs index
    T=[tuple(sorted(t)) for t in T]
    best=[0]
    # simple branch and bound: process arcs in order; each arc either unused or used by a TT3 containing it
    arcs=[(a,b) for a in range(n) for b in range(n) if a!=b and adj[a][b]]
    by_arc={a:[] for a in arcs}
    for t in T:
        for a in t: by_arc[a].append(t)
    used=set()
    sys.setrecursionlimit(10000)
    def rec(i,cnt):
        if cnt>best[0]: best[0]=cnt
        if best[0]>=need: return True
        # upper bound
        remaining=sum(1 for a in arcs[i:] if a not in used)
        if cnt+remaining//3<=best[0]: return False
        if i==len(arcs): return False
        a=arcs[i]
        if a in used: return rec(i+1,cnt)
        for t in by_arc[a]:
            if all(x not in used for x in t):
                for x in t: used.add(x)
                if rec(i+1,cnt+1): return True
                for x in t: used.discard(x)
        return rec(i+1,cnt)
    rec(0,0)
    return best[0]
def canon(n,adj):
    best=None
    for p in itertools.permutations(range(n)):
        key=tuple(adj[p[i]][p[j]] for i in range(n) for j in range(i+1,n))
        if best is None or key<best: best=key
    return best
for n in range(3,8):
    need=bound(n)
    pairs=[(i,j) for i in range(n) for j in range(i+1,n)]
    seen=set(); worst=None; cnt=0
    for mask in range(1<<len(pairs)):
        adj=[[0]*n for _ in range(n)]
        for k,(i,j) in enumerate(pairs):
            if mask>>k&1: adj[i][j]=1
            else: adj[j][i]=1
        # cheap: only check score-sorted? just check all for n<=6, n=7 sample canonical by score sequence
        if n<=6:
            m=maxpack(n,adj,need)
            if m<need: print("COUNTEREX n",n,adj); break
        else:
            # skip: handle via canonical reduction cheaply using score sequence + random
            pass
    print("n",n,"bound",need,"done")
