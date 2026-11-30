import sys,itertools
sys.path.insert(0,'/tmp/w/r')
from mk import *
def submask(mask,verts):
    m=0
    for b,j in enumerate(verts):
        for a in range(b):
            if edgeBit(mask,verts[a],j): m|=1<<(b*(b-1)//2+a)
    return m
def canon(mask,k):
    best=None
    for p in itertools.permutations(range(k)):
        m=0
        for j in range(k):
            for i in range(j):
                a,b=p[i],p[j]
                if symEdge(mask,a,b): 
                    x,y=min(i,j),max(i,j); m|=1<<(y*(y-1)//2+x)
        if best is None or m<best: best=m
    return best
if __name__=='__main__':
    gname=sys.argv[1]; n=int(sys.argv[2]); mask=int(sys.argv[3],0); k=int(sys.argv[4])
    seen={}
    for verts in itertools.combinations(range(n),k):
        sm=submask(mask,verts); cm=canon(sm,k)
        seen.setdefault(cm,(verts,sm))
    print('distinct subgraphs',len(seen),flush=True)
    for cm,(verts,sm) in seen.items():
        r=min(job((k,sm,gname,8,oi,s)) for oi,s in ((0,0),(2,1)))
        print(verts,sm,'canon',cm,'toks',r[0],flush=True)
