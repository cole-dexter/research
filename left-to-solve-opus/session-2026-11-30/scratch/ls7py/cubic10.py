import networkx as nx, sys, itertools
sys.setrecursionlimit(10000)
sys.path.insert(0,'/tmp/claude-0/wf/scratch/ls7py')
from regmax import counts
n=int(sys.argv[1]); r=3
# generate r-regular graphs on n vertices up to iso: backtracking edges in lexicographic order
deg=[0]*n; adj=[set() for _ in range(n)]
found={}
def rec(u):
    while u<n and deg[u]==r: u+=1
    if u==n:
        g=nx.Graph(); g.add_nodes_from(range(n)); g.add_edges_from((a,b) for a in range(n) for b in adj[a] if a<b)
        h=nx.weisfeiler_lehman_graph_hash(g, iterations=4)
        lst=found.setdefault(h,[])
        for g2 in lst:
            if nx.is_isomorphic(g,g2): return
        lst.append(g); return
    # choose next neighbor v>u for u (neighbors added in increasing order)
    last = max([v for v in adj[u] if v>u], default=u)
    for v in range(last+1, n):
        if deg[v]<r:
            # symmetry pruning: for u=0 neighbors must be 1..r
            if u==0 and v!=last+1: continue
            adj[u].add(v); adj[v].add(u); deg[u]+=1; deg[v]+=1
            rec(u)
            adj[u].remove(v); adj[v].remove(u); deg[u]-=1; deg[v]-=1
rec(0)
graphs=[g for l in found.values() for g in l]
print('num graphs', len(graphs))
d=n-1-r
rows=[]
for gc in graphs:
    # gc is complement; G = complement of gc
    G=[set(range(n))-set(gc[u])-{u} for u in range(n)]
    c=counts(G)
    comps=list(nx.connected_components(gc))
    t=sum(1 for C in comps if len(C)==r+1 and gc.subgraph(C).number_of_edges()==(r+1)*r//2)
    form = t>=1 and n-(r+1)*t < 2*(r+1)
    rows.append((sorted(len(C) for C in comps), c, form, gc))
for qi,name in enumerate(['i','N','Ndom']):
    mx=max(x[1][qi] for x in rows)
    maxs=[(x[0],x[2]) for x in rows if x[1][qi]==mx]
    print(n,d,name,mx,maxs, '' if all(f for _,f in maxs) else '<-- COUNTEREXAMPLE')
