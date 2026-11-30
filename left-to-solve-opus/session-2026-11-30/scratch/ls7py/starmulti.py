import itertools, sys, networkx as nx
from pysat.solvers import Glucose4
def star_colorable(n, edges, k):
    m=len(edges)
    var=lambda e,c: e*k+c+1
    s=Glucose4()
    for e in range(m):
        s.add_clause([var(e,c) for c in range(k)])
        for c1 in range(k):
            for c2 in range(c1+1,k): s.add_clause([-var(e,c1),-var(e,c2)])
    inc=[[e for e,(a,b) in enumerate(edges) if v in (a,b)] for v in range(n)]
    for v in range(n):
        for e,f in itertools.combinations(inc[v],2):
            for c in range(k): s.add_clause([-var(e,c),-var(f,c)])
    # paths of length 4 with distinct vertices and cycles of length 4: forbid bichromatic (e1=e3 and e2=e4 colors)
    other=lambda e,v: edges[e][1] if edges[e][0]==v else edges[e][0]
    walks=set()
    for e0 in range(m):
        for (v0,v1) in (edges[e0], edges[e0][::-1]):
            for e1 in inc[v1]:
                if e1==e0: continue
                v2=other(e1,v1)
                if v2 in (v0,v1): continue
                for e2 in inc[v2]:
                    if e2==e1: continue
                    v3=other(e2,v2)
                    if v3 in (v0,v1,v2): continue
                    for e3 in inc[v3]:
                        if e3==e2: continue
                        v4=other(e3,v3)
                        if v4 in (v1,v2,v3): continue
                        # v4==v0 gives a 4-cycle, else path with 5 distinct vertices
                        walks.add((e0,e1,e2,e3))
    for (a,b,c_,d) in walks:
        # forbid col(a)=col(c_) and col(b)=col(d)
        for x in range(k):
            for y in range(k):
                s.add_clause([-var(a,x),-var(c_,x),-var(b,y),-var(d,y)])
    r=s.solve(); s.delete(); return r
def gen_multigraphs(n):
    pairs=list(itertools.combinations(range(n),2))
    res={}
    deg=[0]*n; mult={}
    def rec(i):
        if i==len(pairs):
            edges=[p for p in pairs for _ in range(mult.get(p,0))]
            G=nx.MultiGraph(); G.add_nodes_from(range(n)); G.add_edges_from(edges)
            if not nx.is_connected(G): return
            h=nx.weisfeiler_lehman_graph_hash(nx.Graph([(a,b,{'w':str(G.number_of_edges(a,b))}) for a,b in set(edges)]), edge_attr='w')
            for g2 in res.get(h,[]):
                if nx.is_isomorphic(G,g2): return
            res.setdefault(h,[]).append(G); return
        a,b=pairs[i]
        for t in range(0, min(3-deg[a],3-deg[b])+1):
            deg[a]+=t;deg[b]+=t; mult[(a,b)]=t
            rec(i+1)
            deg[a]-=t;deg[b]-=t
        mult[(a,b)]=0
    rec(0)
    return [g for l in res.values() for g in l]
for n in range(int(sys.argv[2]) if len(sys.argv)>2 else 2,int(sys.argv[1])+1):
    gs=gen_multigraphs(n)
    worst=0; bad=[]
    for G in gs:
        edges=list((a,b) for a,b in G.edges())
        if not star_colorable(n,edges,6):
            bad.append(edges)
    print(n,len(gs),'need>6:',len(bad), bad[:3], flush=True)
