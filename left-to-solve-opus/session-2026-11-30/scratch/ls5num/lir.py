import networkx as nx
from networkx.generators.atlas import graph_atlas_g
# edge state: 0 = both copies color0, 1 = both color1, 2 = split
def solvable(G):
    E=list(G.edges()); n=G.number_of_nodes()
    nodes=list(G.nodes())
    # order edges by BFS
    inc={v:[] for v in nodes}
    for idx,(u,v) in enumerate(E): inc[u].append(idx); inc[v].append(idx)
    st=[None]*len(E)
    # last edge index touching each vertex
    last={v:max(inc[v]) if inc[v] else -1 for v in nodes}
    def deg(v,c):
        s=0
        for i in inc[v]:
            x=st[i]
            if x==2: s+=1
            elif x==c: s+=2
        return s
    def ok_edge(i):
        u,v=E[i]; x=st[i]
        cols=[0,1] if x==2 else [x]
        return all(deg(u,c)!=deg(v,c) for c in cols)
    def rec(i):
        if i==len(E): return True
        u,v=E[i]
        for x in (2,0,1):
            st[i]=x
            good=True
            # check edges all of whose endpoint incidences are assigned
            for w in (u,v):
                if last[w]==i:
                    for j in inc[w]:
                        a,b=E[j]
                        if last[a]<=i and last[b]<=i and not ok_edge(j): good=False;break
                if not good: break
            if good and rec(i+1): return True
        st[i]=None
        return False
    return rec(0)
cnt=0;bad=[]
for G in graph_atlas_g():
    if G.number_of_nodes()<2 or not nx.is_connected(G): continue
    if G.number_of_nodes()==2: continue
    cnt+=1
    if not solvable(G): bad.append(list(G.edges())); print("FAIL",list(G.edges()),flush=True)
print("checked",cnt,"fail",len(bad))
