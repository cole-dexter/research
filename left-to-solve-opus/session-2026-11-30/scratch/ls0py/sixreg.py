import itertools, sys
from functools import lru_cache
def has6(n,pairs,m):
    # exists x<=m, nonzero, each vertex degree in {0,6}
    E=len(pairs)
    inc=[[k for k,(a,b) in enumerate(pairs) if v in (a,b)] for v in range(n)]
    # DFS over edges with partial degrees; prune deg>6
    x=[0]*E
    deg=[0]*n
    # order edges; for each vertex, last edge index
    last=[max(inc[v]) if inc[v] else -1 for v in range(n)]
    sys.setrecursionlimit(10000)
    def rec(k):
        if k==E:
            return any(deg) 
        a,b=pairs[k]
        for c in range(0,m[k]+1):
            if deg[a]+c>6 or deg[b]+c>6: break
            deg[a]+=c; deg[b]+=c
            ok=True
            for v in (a,b):
                if last[v]==k and deg[v] not in (0,6): ok=False
            if ok and rec(k+1):
                deg[a]-=c; deg[b]-=c; return True
            deg[a]-=c; deg[b]-=c
        return False
    return rec(0)
def search(n,maxmult=5):
    pairs=list(itertools.combinations(range(n),2))
    E=len(pairs)
    m=[0]*E; deg=[0]*n
    cnt=[0,0]
    need=10*n+1
    def rec(k,tot):
        # upper bound on remaining total degree
        rem=sum(11-d for d in deg)
        if tot+rem<need: return
        if k==E:
            if tot>=need:
                cnt[0]+=1
                if not has6(n,pairs,m):
                    print("COUNTEREX",n,m); cnt[1]+=1
            return
        a,b=pairs[k]
        for c in range(min(maxmult,11-deg[a],11-deg[b]),-1,-1):
            m[k]=c; deg[a]+=c; deg[b]+=c
            rec(k+1,tot+2*c)
            deg[a]-=c; deg[b]-=c
        m[k]=0
    rec(0,0)
    print(n,"graphs",cnt[0],"counterex",cnt[1]); sys.stdout.flush()
for n in range(2,int(sys.argv[1])+1): search(n)
