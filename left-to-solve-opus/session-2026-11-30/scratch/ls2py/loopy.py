import networkx as nx, itertools, sys
from collections import Counter, defaultdict
def polys(G):
    nodes=list(G.nodes()); n=len(nodes); idx={v:i for i,v in enumerate(nodes)}
    E=sorted([tuple(sorted((idx[u],idx[v]))) for u,v in G.edges()])
    key=lambda e:e[0]*n+e[1]
    m=len(E)
    U=Counter(); L=Counter(); TS=Counter()
    for mask in range(1<<m):
        F=[E[i] for i in range(m) if mask>>i&1]
        # union-find
        par=list(range(n))
        def f(x):
            while par[x]!=x: x=par[x]
            return x
        acyc=True
        for a,b in F:
            ra,rb=f(a),f(b)
            if ra==rb: acyc=False
            else: par[ra]=rb
        comps=defaultdict(list)
        for v in range(n): comps[f(v)].append(v)
        compsizes=tuple(sorted(len(c) for c in comps.values()))
        TS[(len(F),compsizes)]+=1
        if not acyc: continue
        # active edges
        A=[]
        for e in E:
            if e in F: continue
            ke=key(e)
            par2=list(range(n))
            def g(x):
                while par2[x]!=x: x=par2[x]
                return x
            for a,b in F:
                if key((a,b))>ke:
                    ra,rb=g(a),g(b)
                    if ra!=rb: par2[ra]=rb
            if g(e[0])==g(e[1]): A.append(e)
        U[(len(A),compsizes)]+=1
        comp_of={}
        for r,c in comps.items():
            for v in c: comp_of[v]=r
        lab=[]
        for r,c in comps.items():
            cnt=sum(1 for a,b in F if comp_of[a]==r)+sum(1 for a,b in A if comp_of[a]==r and comp_of[b]==r)
            lab.append(cnt)
        L[(m-len(F)-len(A),tuple(sorted(lab)))]+=1
    return frozenset(U.items()),frozenset(L.items()),frozenset(TS.items())
data=[]
for G in nx.graph_atlas_g():
    if G.number_of_nodes()==0 or G.number_of_nodes()>int(sys.argv[1]): continue
    u,l,t=polys(G)
    data.append((G,u,l,t))
print("graphs",len(data))
# check equivalence classes
from collections import defaultdict
byU=defaultdict(list); byL=defaultdict(list); byT=defaultdict(list)
for i,(G,u,l,t) in enumerate(data):
    byU[u].append(i); byL[l].append(i); byT[t].append(i)
partU=set(frozenset(v) for v in byU.values()); partL=set(frozenset(v) for v in byL.values()); partT=set(frozenset(v) for v in byT.values())
print("U classes",len(partU),"L classes",len(partL),"T classes",len(partT))
print("U==L partition",partU==partL,"U==T",partU==partT)
for c in partU:
    if len(c)>1: print("U-collision",[list(data[i][0].edges()) for i in c])
for c in partL:
    if len(c)>1: print("L-collision",[list(data[i][0].edges()) for i in c])
