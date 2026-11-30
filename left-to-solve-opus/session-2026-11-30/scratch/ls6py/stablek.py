import networkx as nx, itertools
from networkx.generators.atlas import graph_atlas_g
def colorable(adj, nv, k):
    order=sorted(range(nv), key=lambda v:-len(adj[v]))
    col=[-1]*nv
    def rec(i):
        if i==nv: return True
        v=order[i]
        used={col[u] for u in adj[v] if col[u]>=0}
        maxc=max(col)+1 if i>0 else 0
        for c in range(min(k,maxc+1)):
            if c not in used:
                col[v]=c
                if rec(i+1): return True
                col[v]=-1
        return False
    return rec(0)
def chi(adj,nv):
    if nv==0: return 0
    k=1
    while not colorable(adj,nv,k): k+=1
    return k
def rhs(G,n,k):
    if G.number_of_edges()==n and all(d==2 for _,d in G.degree()) and nx.is_connected(G): return True
    for comp in nx.connected_components(G):
        H=G.subgraph(comp); m=len(comp)
        degs=[d for _,d in H.degree()]
        ispath = (H.number_of_edges()==m-1) and max(degs+[0])<=2
        iscyc = (H.number_of_edges()==m) and all(d==2 for d in degs) and m>=4*k-3
        if not(ispath or iscyc): return False
    return True
mism=[]
for k,ns in [(2,[5,6,7]),(3,[7])]:
  for G in graph_atlas_g():
    n=G.number_of_nodes()
    if n not in ns: continue
    S=[s for s in itertools.combinations(range(n),k) if not any(G.has_edge(a,b) for a,b in itertools.combinations(s,2))]
    idx={s:i for i,s in enumerate(S)}
    adj=[[j for j,t in enumerate(S) if not set(s)&set(t)] for s in S]
    c=chi(adj,len(S))
    L = (c==n-2*k+2)
    R = rhs(G,n,k)
    if L!=R: mism.append((k,n,list(G.edges()),c,L,R))
print(len(mism))
for m in mism[:20]: print(m)
