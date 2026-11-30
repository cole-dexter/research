import random, sys
sys.setrecursionlimit(100000)
def two_linear(n, edges):
    # order edges by BFS-ish for propagation
    m=len(edges)
    deg=[[0]*n for _ in range(2)]
    parent=[[list(range(n)) for _ in range(2)]]
    col=[-1]*m
    # use simple union-find without path compression for backtracking via stack of changes
    par=[list(range(n)),list(range(n))]
    def find(c,x):
        while par[c][x]!=x: x=par[c][x]
        return x
    def rec(i):
        if i==m: return True
        u,v=edges[i]
        for c in (0,1):
            if deg[c][u]<2 and deg[c][v]<2:
                ru,rv=find(c,u),find(c,v)
                if ru!=rv:
                    deg[c][u]+=1; deg[c][v]+=1; par[c][ru]=rv; col[i]=c
                    if rec(i+1): return True
                    deg[c][u]-=1; deg[c][v]-=1; par[c][ru]=ru
        return False
    return rec(0)
def gen(n, rng):
    adj=[set() for _ in range(n)]
    edges=[]
    # start with an edge
    order=list(range(n))
    for k in range(1,n):
        cand=[i for i in range(k) if len(adj[i])<4]
        r=rng.choice([1,2,2,2])
        r=min(r,len(cand))
        nb=rng.sample(cand,r)
        for j in nb:
            adj[k].add(j); adj[j].add(k); edges.append((j,k))
    return adj,edges
rng=random.Random(int(sys.argv[1]) if len(sys.argv)>1 else 1)
cnt=0
for trial in range(2000000):
    n=rng.randint(6,16)
    adj,edges=gen(n,rng)
    if max(len(a) for a in adj)!=4: continue
    # reorder edges: sort by vertex order for propagation
    e2=sorted(edges,key=lambda e:(max(e),min(e)))
    cnt+=1
    if not two_linear(n,e2):
        print("COUNTEREX",n,edges); sys.stdout.flush(); break
print("checked",cnt)
