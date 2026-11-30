import networkx as nx, itertools, math
def eo(G):
    nodes=list(G.nodes()); idx={v:i for i,v in enumerate(nodes)}
    E=[(idx[u],idx[v]) for u,v in G.edges()]
    n=len(nodes)
    # count orientations with indeg=outdeg via DFS with pruning
    deg=[0]*n
    for u,v in E: deg[u]+=1; deg[v]+=1
    need=[d//2 for d in deg]
    out=[0]*n; inn=[0]*n
    rem=deg[:]
    cnt=0
    def rec(i):
        nonlocal cnt
        if i==len(E): cnt+=1; return
        u,v=E[i]
        rem[u]-=1; rem[v]-=1
        # u->v
        if out[u]<need[u] and inn[v]<need[v]:
            out[u]+=1; inn[v]+=1
            if out[u]+rem[u]>=need[u] or True:
                rec(i+1)
            out[u]-=1; inn[v]-=1
        if out[v]<need[v] and inn[u]<need[u]:
            out[v]+=1; inn[u]+=1
            rec(i+1)
            out[v]-=1; inn[u]-=1
        rem[u]+=1; rem[v]+=1
    rec(0)
    return cnt
K={0:1}
for d in (2,4,6):
    K[d]=eo(nx.complete_graph(d+1))
print(K)
worst=0
for G in nx.graph_atlas_g():
    if G.number_of_nodes()==0: continue
    degs=[d for _,d in G.degree()]
    if any(d%2 for d in degs): continue
    c=eo(G)
    b=1.0
    for d in degs: b*=K[d]**(1/(d+1))
    r=c/b
    if r>worst: worst=r; print("ratio",r,G.number_of_nodes(),list(G.edges()),c,b)
print("max ratio",worst)
