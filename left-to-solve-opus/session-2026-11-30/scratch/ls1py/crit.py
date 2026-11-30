import itertools, sys
from functools import lru_cache
def colorable(n, edges, k):
    # edges: list of (u,v); backtracking proper edge coloring with k colors
    m=len(edges)
    if m==0: return True
    # order edges by degree
    used=[[False]*k for _ in range(n)]
    order=sorted(range(m), key=lambda i: 0)
    def bt(i):
        if i==m: return True
        u,v=edges[i]
        # symmetry: colors beyond first unused color equivalent
        for c in range(k):
            if not used[u][c] and not used[v][c]:
                used[u][c]=used[v][c]=True
                if bt(i+1): return True
                used[u][c]=used[v][c]=False
        return False
    return bt(0)
def chi_index_is(n, edges, delta):
    return (not colorable(n,edges,delta)) and colorable(n,edges,delta+1)
def connected(n, mult):
    seen={0}; st=[0]
    while st:
        x=st.pop()
        for y in range(n):
            if y not in seen and mult.get((min(x,y),max(x,y)),0)>0:
                seen.add(y); st.append(y)
    return len(seen)==n
N=int(sys.argv[1]); MAXM=int(sys.argv[2])
pairs=list(itertools.combinations(range(N),2))
found=0; checked=0
for mults in itertools.product(range(MAXM+1), repeat=len(pairs)):
    mult=dict(zip(pairs,mults))
    deg=[0]*N
    for (u,v),c in mult.items(): deg[u]+=c; deg[v]+=c
    if min(deg)==0: continue
    D=max(deg); m=sum(mults)
    if D<2: continue
    if not ((2*D+2)*N > 6*m): continue
    if not connected(N,mult): continue
    edges=[e for e,c in mult.items() for _ in range(c)]
    edges.sort(key=lambda e: -(deg[e[0]]+deg[e[1]]))
    checked+=1
    if not chi_index_is(N,edges,D): continue
    # criticality: removing any one edge makes it D-colorable (enough: edge-critical implies all proper subgraphs)
    ok=True
    for i in range(len(edges)):
        if i>0 and edges[i]==edges[i-1]: continue
        sub=edges[:i]+edges[i+1:]
        if not colorable(N,sub,D): ok=False; break
    if ok:
        print("COUNTEREXAMPLE", N, mult, D, m); found+=1
print("N",N,"maxmult",MAXM,"checked",checked,"found",found)
