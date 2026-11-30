import itertools, math, sys
from fractions import Fraction
sys.setrecursionlimit(10000)
def bound(n):
    return max(0, math.ceil(Fraction(n*(n-1),6)-Fraction(n,3)))
def maxpack(n,adj,need):
    arcs=[(a,b) for a in range(n) for b in range(n) if a!=b and adj[a][b]]
    idx={a:i for i,a in enumerate(arcs)}
    by_arc=[[] for _ in arcs]
    for a in range(n):
        for b in range(n):
            if a==b or not adj[a][b]: continue
            for c in range(n):
                if c==a or c==b: continue
                if adj[b][c] and adj[a][c]:
                    t=(idx[(a,b)],idx[(b,c)],idx[(a,c)])
                    for x in t: by_arc[x].append(t)
    used=[False]*len(arcs)
    best=[0]
    def rec(i,cnt,free):
        if cnt>best[0]: best[0]=cnt
        if best[0]>=need: return True
        if cnt+free//3<=best[0]: return False
        while i<len(arcs) and used[i]: i+=1
        if i==len(arcs): return False
        for t in by_arc[i]:
            if not used[t[0]] and not used[t[1]] and not used[t[2]]:
                for x in t: used[x]=True
                if rec(i+1,cnt+1,free-3): return True
                for x in t: used[x]=False
        used[i]=True
        r=rec(i+1,cnt,free-1)
        used[i]=False
        return r
    rec(0,0,len(arcs))
    return best[0]
def canon(n,adj):
    # refine by score
    sc=[sum(adj[i]) for i in range(n)]
    groups={}
    for i in range(n): groups.setdefault(sc[i],[]).append(i)
    keys=sorted(groups)
    best=None
    for combo in itertools.product(*[itertools.permutations(groups[k]) for k in keys]):
        p=[v for g in combo for v in g]
        key=tuple(adj[p[i]][p[j]] for i in range(n) for j in range(i+1,n))
        if best is None or key<best: best=key
    return best
def fromkey(n,key):
    adj=[[0]*n for _ in range(n)]
    k=0
    for i in range(n):
        for j in range(i+1,n):
            if key[k]: adj[i][j]=1
            else: adj[j][i]=1
            k+=1
    return adj
classes={3:set()}
for key in itertools.product([0,1],repeat=3):
    classes[3].add(canon(3,fromkey(3,key)))
for n in range(4,10):
    need=bound(n)
    new=set(); minpack=10**9; nchk=0
    for key in classes[n-1]:
        base=fromkey(n-1,key)
        for mask in range(1<<(n-1)):
            adj=[row+[0] for row in base]+[[0]*n]
            for i in range(n-1):
                if mask>>i&1: adj[n-1][i]=1
                else: adj[i][n-1]=1
            m=maxpack(n,adj,need); nchk+=1
            if m<need:
                print("COUNTEREXAMPLE",n,adj,m,need); sys.stdout.flush()
            if n<=8: new.add(canon(n,adj))
    classes[n]=new
    print("n",n,"need",need,"checked",nchk,"classes",len(new)); sys.stdout.flush()
