import itertools, sys
def cycles(nv, edges):
    adj={v:set() for v in range(nv)}
    for u,v in edges: adj[u].add(v); adj[v].add(u)
    res=set()
    def dfs(start,cur,path,vis):
        for w in adj[cur]:
            if w==start and len(path)>=3:
                vs=frozenset(path); es=frozenset(frozenset((path[i],path[(i+1)%len(path)])) for i in range(len(path)))
                res.add((vs,es))
            elif w not in vis and w>start:
                vis.add(w); path.append(w); dfs(start,w,path,vis); path.pop(); vis.remove(w)
    for s in range(nv): dfs(s,s,[s],{s})
    return list(res)
def search(nv,edges,k):
    cyc=cycles(nv,edges)
    items=[('v',v) for v in range(nv)]+[('e',frozenset(e)) for e in edges]
    # each cycle: list of item indices
    pos={it:i for i,it in enumerate(items)}
    cl=[[pos[('v',v)] for v in vs]+[pos[('e',e)] for e in es] for vs,es in cyc]
    last=[max(c) for c in cl]
    bylast={}
    for ci,c in enumerate(cl): bylast.setdefault(last[ci],[]).append(c)
    w=[0]*len(items); sols=[0]
    def rec(i):
        if i==len(items): return True
        for val in range(k):
            w[i]=val
            ok=all(sum(w[j] for j in c)%k!=0 for c in bylast.get(i,[]))
            if ok and rec(i+1): return True
        return False
    return rec(0), len(cyc)
K=lambda n: [(i,j) for i in range(n) for j in range(i+1,n)]
print("K4 Z2", search(4,K(4),2))
print("K5 Z3", search(5,K(5),3))
# K33
print("K33 Z2", search(6,[(i,j) for i in range(3) for j in range(3,6)],2))
