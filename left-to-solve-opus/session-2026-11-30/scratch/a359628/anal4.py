from anal3 import load
import itertools
for n in range(5,10):
    rows=load(n)
    tot=0; bad=0; ex=None; totmax=0; badmax=0
    for e,d in rows:
        indeg=[0]*n
        for u in range(n): indeg[e[u]]+=1
        mx=max(indeg)
        for v in range(n):
            if indeg[v]!=0: continue
            for z in range(n):
                for w in range(n):
                    if len({v,z,w})<3: continue
                    if indeg[z]>indeg[w]:
                        tot+=1
                        if d[v][z]>d[v][w]:
                            bad+=1
                            if ex is None: ex=(e,v,z,w,d[v][z],d[v][w])
                    if indeg[z]==mx:
                        totmax+=1
                        if d[v][z]>d[v][w]: badmax+=1
    print(n,'pairs indeg(z)>indeg(w), v leaf:',tot,'violations',bad,ex,' | z maxindeg:',totmax,badmax)
