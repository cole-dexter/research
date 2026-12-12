"""Independent check of arbitrary-rank formula by Cayley paths. Output columns d,n,p,actual,predicted."""
from math import comb
import numpy as np
from sympy import factorint

def basis(d,n):
    shape = (n,)*d
    nodes = list(np.ndindex(shape))
    width = d*n**d
    edge = np.arange(width).reshape(shape+(d,))
    path = np.zeros(shape+(width,),dtype=np.int16)
    tree = set()
    for q in nodes[1:]:
        k=next(i for i in range(d) if q[i])
        prev=list(q)
        prev[k]-=1
        prev=tuple(prev)
        path[q]=path[prev]
        j=edge[prev+(k,)]
        path[q][j]+=1
        tree.add(j)
    chords=[j for j in range(width) if j not in tree]
    assert len(chords)==(d-1)*n**d+1
    cycles=[]
    for q in nodes:
        for i in range(d):
            j=edge[q+(i,)]
            if j not in tree:
                dest=list(q)
                dest[i]=(dest[i]+1)%n
                row=path[q]-path[tuple(dest)]
                row[j]+=1
                cycles.append(row)
    mat=np.array(cycles)
    assert np.array_equal(mat[:,chords],np.eye(len(chords)))
    return nodes,path,mat,chords

def calc(d,n):
    nodes,path,cycles,chords=basis(d,n)
    ranks={p:{} for p in factorint(n)}
    for q in nodes:
        raw=np.vstack([cycles,path[q]]).reshape((-1,)+(n,)*d+(d,))
        sums=sum(np.roll(raw,tuple(k*j for k in q),axis=tuple(range(1,d+1))) for j in range(n))
        for p,pivots in ranks.items():
            prog=sums.reshape(len(raw),-1)[:,chords]%p
            while prog.size:
                nz=np.nonzero(np.any(prog,axis=0))[0]
                if not len(nz):break
                k=nz[0]
                if k not in pivots:
                    v=prog[np.nonzero(prog[:,k])[0][0]]
                    pivots[k]=v*pow(int(v[k]),-1,p)%p
                prog=(prog-prog[:,k,None]*pivots[k])%p
    for p,pivots in ranks.items():
        actual=len(chords)-len(pivots)
        f=d*comb(d+p-1,p-1)-comb(d+p,p)+1+d-comb(d+p-1,p)
        predicted=f+((n//p)**d-1)*(d-1)*comb(d+p-2,p-2)
        print(d,n,p,actual,predicted,flush=True)
        assert actual==predicted
if __name__=='__main__':
    for d,n in [(1,2),(1,3),(1,6),(2,6),(3,2),(3,3),(4,2),(5,2),(4,3),(3,5),(3,6)]:
        calc(d,n)
