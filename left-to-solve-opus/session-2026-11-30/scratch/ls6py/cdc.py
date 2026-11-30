import itertools, sys
import networkx as nx
def multigraphs(n):
    # multiplicity matrices, loopless, row sums 3, connected
    pairs=[(i,j) for i in range(n) for j in range(i+1,n)]
    res=[]
    deg=[0]*n
    m={}
    def rec(idx):
        if idx==len(pairs):
            if all(d==3 for d in deg): res.append(dict(m))
            return
        i,j=pairs[idx]
        # prune: vertex i's last pair is (i,n-1)
        for k in range(0,4):
            if deg[i]+k>3 or deg[j]+k>3: break
            deg[i]+=k;deg[j]+=k; m[(i,j)]=k
            ok=True
            if j==n-1 and deg[i]!=3: ok=False
            if ok: rec(idx+1)
            deg[i]-=k;deg[j]-=k
        m.pop((i,j),None)
    rec(0)
    return res
def edges_of(mm):
    E=[]
    for (i,j),k in mm.items():
        for _ in range(k): E.append((i,j))
    return E
def connected_without(n,E,skip):
    G=nx.MultiGraph(); G.add_nodes_from(range(n))
    for idx,(a,b) in enumerate(E):
        if idx!=skip: G.add_edge(a,b)
    return nx.is_connected(G)
def nu(n,E):
    inc=[[] for _ in range(n)]
    for idx,(a,b) in enumerate(E):
        inc[a].append(idx); inc[b].append(idx)
    m=len(E)
    count=0
    for bits in range(1<<m):
        # half-edge darts: a "strand" at edge e is (e, other edge at endpoint u). For edge e=(a,b): at a the other edges f1<f2; at b other edges g1<g2.
        # bit 0: strand (e,f1)@a continues as (e,g1)@b ; bit 1: as (e,g2)@b
        # Build successor: state = (edge e, entering vertex v, previous edge p) ... trace transitions
        # Represent transition t = (v, frozenset{e,f}). Each transition used once. Trails: sequence of transitions linked via edges.
        link={}
        for e,(a,b) in enumerate(E):
            fa=[f for f in inc[a] if f!=e]; gb=[g for g in inc[b] if g!=e]
            if (bits>>e)&1==0:
                link[(e,a,fa[0])]=(e,b,gb[0]); link[(e,a,fa[1])]=(e,b,gb[1])
            else:
                link[(e,a,fa[0])]=(e,b,gb[1]); link[(e,a,fa[1])]=(e,b,gb[0])
        # make symmetric
        full={}
        for x,y in link.items(): full[x]=y; full[y]=x
        # transition at vertex v between edges e and f: strands (e,v,f) and (f,v,e) are the two ends of that transition
        seen=set(); ok=True
        for e,(a,b) in enumerate(E):
            for v in (a,b):
                for f in inc[v]:
                    if f==e: continue
                    st=(e,v,f)
                    if st in seen: continue
                    # trace trail: start at transition at v between e,f; go along f out of v
                    edgeset=[]; verts=[]
                    cur=(f,v,e)  # strand on edge f at v (transition partner e)
                    start=cur
                    while True:
                        seen.add(cur); 
                        g,w,p=cur
                        seen.add((p,w,g))
                        edgeset.append(g); verts.append(w)
                        nxt=full[cur]  # strand on edge g at other end
                        g2,w2,q=nxt
                        seen.add(nxt); seen.add((q,w2,g2))
                        cur=(q,w2,g2)
                        if cur==start: break
                    if len(set(edgeset))!=len(edgeset) or len(set(verts))!=len(verts): ok=False;break
                if not ok: break
            if not ok: break
        if ok: count+=1
    return count
for n in [2,4,6,8]:
    mgs=multigraphs(n)
    worst=None; viol=[]
    for mm in mgs:
        E=edges_of(mm)
        if not connected_without(n,E,-1): continue
        if not all(connected_without(n,E,s) for s in range(len(E))): continue
        v=nu(n,E)
        if v< 2**(n//2-1): viol.append((mm,v))
        if worst is None or v<worst[1]: worst=(mm,v)
    print(n,len(mgs),"min nu",worst,"viol",len(viol),viol[:3],flush=True)
