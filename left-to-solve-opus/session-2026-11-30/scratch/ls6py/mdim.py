import networkx as nx, itertools, sys
def dims(G):
    V=list(G.nodes()); n=len(V)
    D=dict(nx.all_pairs_shortest_path_length(G))
    E=list(G.edges())
    def vres(S):
        seen=set()
        for v in V:
            key=tuple(D[s][v] for s in S)
            if key in seen: return False
            seen.add(key)
        return True
    def eres(S):
        seen=set()
        for (a,b) in E:
            key=tuple(min(D[s][a],D[s][b]) for s in S)
            if key in seen: return False
            seen.add(key)
        return True
    dv=de=None
    for k in range(0,n+1):
        for S in itertools.combinations(V,k):
            if dv is None and vres(S): dv=k
            if de is None and eres(S): de=k
            if dv is not None and de is not None: break
        if dv is not None and de is not None: break
    return dv,de
if __name__=="__main__":
    from networkx.generators.atlas import graph_atlas_g
    worst1=[];worst2=[]
    for G in graph_atlas_g():
        n=G.number_of_nodes()
        if n==0 or not nx.is_connected(G): continue
        c=G.number_of_edges()-n+1
        dv,de=dims(G)
        if n!=2 and abs(dv-de)>c: worst1.append((n,list(G.edges()),dv,de,c))
        if min(dict(G.degree()).values())>=2 and not (G.number_of_edges()==n and all(d==2 for _,d in G.degree())):
            if dv>2*c-1 or de>2*c-1: worst2.append((n,list(G.edges()),dv,de,c))
    print("2010.10326 violations:",len(worst1)); print(worst1[:5])
    print("2108.09573 violations:",len(worst2)); print(worst2[:5])
