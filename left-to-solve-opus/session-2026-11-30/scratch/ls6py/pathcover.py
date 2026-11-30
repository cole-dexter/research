import itertools, random, sys
def deficiency(m,n,adj):  # adj[b] = set of A-neighbors
    best=0
    for r in range(m+1):
        for S in itertools.combinations(range(m),r):
            Ss=set(S)
            cnt=sum(1 for b in range(n) if len(adj[b]&Ss)>=2)
            best=max(best,r-cnt)
    return best
def maxforest(m,n,adj):
    # choose for each b a pair of neighbors or none; result must be linear forest on A
    opts=[[None]+list(itertools.combinations(sorted(adj[b]),2)) for b in range(n)]
    best=0
    deg=[0]*m; parent=list(range(m))
    def find(x):
        while parent[x]!=x: x=parent[x]
        return x
    def rec(i,cnt):
        nonlocal best
        if cnt+(n-i)<=best: return
        if i==n:
            best=max(best,cnt); return
        for o in opts[i]:
            if o is None:
                rec(i+1,cnt); continue
            u,v=o
            if deg[u]>=2 or deg[v]>=2: continue
            ru,rv=find(u),find(v)
            if ru==rv: continue
            deg[u]+=1;deg[v]+=1; parent[ru]=rv
            rec(i+1,cnt+1)
            parent[ru]=ru; deg[u]-=1; deg[v]-=1
    rec(0,0)
    return best
random.seed(int(sys.argv[1]))
import time
t0=time.time(); tested=0
while time.time()-t0<float(sys.argv[2]):
    m=random.randint(2,7); n=random.randint(1,7)
    p=random.random()
    adj=[set(a for a in range(m) if random.random()<p) for b in range(n)]
    pc=m-maxforest(m,n,adj)
    d=deficiency(m,n,adj)
    tested+=1
    if pc>d:
        print("COUNTEREX",m,n,[sorted(x) for x in adj],pc,d,flush=True); break
print("tested",tested)
