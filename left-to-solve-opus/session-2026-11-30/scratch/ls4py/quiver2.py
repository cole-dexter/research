import itertools, sys
exec(open('/tmp/claude-0/wf/scratch/ls4py/quiver.py').read().split('h=int(sys.argv[1])')[0])
def depth_search(v,D):
    frontier={v}; seen={v}
    for d in range(D+1):
        for u in frontier:
            if acyclic(u): return d
        nf=set()
        for u in frontier:
            for k in range(4):
                w=mutate(u,k)
                if w not in seen: seen.add(w); nf.add(w)
        frontier=nf
    return None
h=int(sys.argv[1]); D=int(sys.argv[2])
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
    if acyclic(v): hasacyc[find(idx[v])]=True
comps={}
for v in allv:
    r=find(idx[v])
    if not hasacyc.get(r,False): comps.setdefault(r,[]).append(v)
print("h",h,"bad comps",len(comps)); sys.stdout.flush()
cnt=0
for r,vs in comps.items():
    # test a few members
    for v in vs[:3]:
        d=depth_search(v,D)
        if d is not None:
            print("CANDIDATE",v,"height",height(v),"depth",d,"compsize",len(vs)); cnt+=1; break
    if cnt>10: break
print("done",cnt)
