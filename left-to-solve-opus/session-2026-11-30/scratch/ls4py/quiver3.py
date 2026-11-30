import itertools, sys
PAIRS=[(0,1),(0,2),(0,3),(1,2),(1,3),(2,3)]
PIDX={}
for t,(i,j) in enumerate(PAIRS): PIDX[(i,j)]=(t,1); PIDX[(j,i)]=(t,-1)
def get(v,i,j):
    if i==j: return 0
    t,s=PIDX[(i,j)]; return s*v[t]
def mutate(v,k):
    out=[]
    for (i,j) in PAIRS:
        bij=v[PAIRS.index((i,j))]
        if i==k or j==k: out.append(-bij)
        else:
            bik=get(v,i,k); bkj=get(v,k,j)
            out.append(bij+max(bik,0)*max(bkj,0)-max(-bik,0)*max(-bkj,0))
    return tuple(out)
def height(v): return max(abs(x) for x in v)
def acyclic(v):
    # repeatedly remove a source (no incoming positive arcs)
    rem=set(range(4))
    while rem:
        src=None
        for x in rem:
            if all(not get(v,y,x)>0 for y in rem if y!=x): src=x; break
        if src is None: return False
        rem.remove(src)
    return True
def depth_search(v,D,H=None):
    frontier={v}; seen={v}
    for d in range(D+1):
        for u in frontier:
            if acyclic(u): return d
        nf=set()
        for u in frontier:
            for k in range(4):
                w=mutate(u,k)
                if w not in seen and (H is None or height(w)<=H): seen.add(w); nf.add(w)
        frontier=nf
    return None
if __name__=="__main__":
    h=int(sys.argv[1]); D=int(sys.argv[2])
    rng=range(-h,h+1)
    allv=list(itertools.product(rng,repeat=6))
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
        if acyclic(v): hasacyc[find(idx[v])]=True
    comps={}
    for v in allv:
        r=find(idx[v])
        if not hasacyc.get(r,False): comps.setdefault(r,[]).append(v)
    print("h",h,"bad comps",len(comps)); sys.stdout.flush()
    cnt=0
    for r,vs in comps.items():
        v=min(vs,key=lambda u:sum(abs(x) for x in u))
        d=depth_search(v,D)
        if d is not None:
            print("CANDIDATE",v,"height",height(v),"depth",d,"compsize",len(vs)); cnt+=1; sys.stdout.flush()
        if cnt>10: break
    print("done",cnt)
