import itertools, sys
from collections import deque
PAIRS=[(0,1),(0,2),(0,3),(1,2),(1,3),(2,3)]
def tomat(v):
    B=[[0]*4 for _ in range(4)]
    for (i,j),x in zip(PAIRS,v):
        B[i][j]=x; B[j][i]=-x
    return B
def tovec(B): return tuple(B[i][j] for i,j in PAIRS)
def mutate(v,k):
    B=tomat(v)
    C=[[0]*4 for _ in range(4)]
    for i in range(4):
        for j in range(4):
            if i==k or j==k: C[i][j]=-B[i][j]
            else:
                C[i][j]=B[i][j]+max(B[i][k],0)*max(B[k][j],0)-max(-B[i][k],0)*max(-B[k][j],0)
    return tovec(C)
def height(v): return max(abs(x) for x in v)
def acyclic(v):
    B=tomat(v)
    for perm in itertools.permutations(range(4)):
        rank={perm[t]:t for t in range(4)}
        if all(not(B[i][j]>0) or rank[i]<rank[j] for i in range(4) for j in range(4)):
            return True
    return False
def search_acyclic(v,H,limit=2000000):
    seen={v}; dq=deque([v])
    while dq:
        u=dq.popleft()
        if acyclic(u): return True
        for k in range(4):
            w=mutate(u,k)
            if height(w)<=H and w not in seen:
                seen.add(w); dq.append(w)
                if len(seen)>limit: return None
    return False
h=int(sys.argv[1]); Hbig=int(sys.argv[2])
rng=range(-h,h+1)
allv=[v for v in itertools.product(rng,repeat=6)]
idx={v:i for i,v in enumerate(allv)}
parent=list(range(len(allv)))
def find(x):
    while parent[x]!=x:
        parent[x]=parent[parent[x]]; x=parent[x]
    return x
for v in allv:
    for k in range(4):
        w=mutate(v,k)
        if height(w)<=h:
            a,b=find(idx[v]),find(idx[w])
            if a!=b: parent[a]=b
hasacyc={}
for v in allv:
    r=find(idx[v])
    if acyclic(v): hasacyc[r]=True
bad=[v for v in allv if not hasacyc.get(find(idx[v]),False)]
print("h",h,"total",len(allv),"components without acyclic member contain",len(bad))
# among bad, test mutation-acyclicity with larger bound; group by component
comps={}
for v in bad: comps.setdefault(find(idx[v]),[]).append(v)
print("num bad comps",len(comps))
cnt=0
for r,vs in comps.items():
    v=vs[0]
    res=search_acyclic(v,Hbig)
    if res:
        print("COUNTEREXAMPLE candidate",v,"height",height(v),"comp size",len(vs)); cnt+=1
        if cnt>10: break
print("done")
