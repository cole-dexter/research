from anal3 import load
for n in range(5,10):
    rows=load(n)
    tot=bad=0; ex=None; totm=badm=0; exm=None
    for e,d in rows:
        indeg=[0]*n
        for u in range(n): indeg[e[u]]+=1
        for v in range(n):
            if indeg[v]!=0: continue
            ind=list(indeg); ind[e[v]]-=1   # in-degrees without v's own edge
            mx=max(ind[x] for x in range(n) if x!=v)
            for z in range(n):
                for w in range(n):
                    if len({v,z,w})<3: continue
                    if ind[z]>ind[w]:
                        tot+=1
                        if d[v][z]>d[v][w]:
                            bad+=1
                            if ex is None: ex=(e,v,z,w,d[v][z],d[v][w])
                    if ind[z]==mx and ind[w]<mx:
                        totm+=1
                        if d[v][z]>d[v][w]:
                            badm+=1
                            if exm is None: exm=(e,v,z,w,d[v][z],d[v][w])
    print(n,'leaf v, indeg\'(z)>indeg\'(w):',tot,'viol',bad,ex,'| z max:',totm,badm,exm)
