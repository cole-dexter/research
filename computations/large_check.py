"""Large optional cross-check by all cycle relations per cyclic subgroup.

The quotient-graph transfer script is not used here. Each cyclic subgroup
needs one generator q because T_q(Z + Z u_q) depends just on the subgroup.
This script uses the path-and-cycle presentation and a direct dense
calculation modulo each prime power. Run with Python 3.10+ and NumPy.
"""
import numpy as np

def direct(n):
    node = np.arange(n*n,dtype=np.int32)
    x,y = node%n,node//n
    # First go north along x=0, then east along each row.
    paths = np.zeros((n*n,2*n*n),dtype=np.int16)
    for i in range(n*n):
        for k in range(y[i]):paths[i,2*n*k+1]=1
        for k in range(x[i]):paths[i,2*n*y[i]+2*k]=1
    chords = np.flatnonzero(~paths.any(axis=0))
    assert len(chords)==n*n+1
    src=chords//2
    dst=((x[src]+(chords%2==0))%n)+n*((y[src]+(chords%2==1))%n)
    loops=paths[src]-paths[dst]
    loops[np.arange(len(chords)),chords]+=1
    seen=set()
    for q in node:
        if q==0:continue
        H=frozenset((k*x[q]%n)+n*(k*y[q]%n) for k in range(n))
        if H in seen:continue
        seen.add(H)
        M=np.vstack((paths[q],loops))
        block=np.zeros((M.shape[0],len(chords)),dtype=np.int16,order='F')
        for h in H:
            t=(x[src]-x[h])%n+n*((y[src]-y[h])%n)
            block+=M[:,2*t+chords%2]
        yield ((n//len(H))*block)%n

def diagonal(n,p):
    # Eliminate only rows with a nonzero coefficient in the pivot column.
    A=np.vstack(list(direct(n)))
    vals=[]
    b=n
    while b>1:
        j=0
        while j<A.shape[1]:
            have=(A[:,j]%p!=0)
            if not have.any():
                j+=1
                continue
            i=have.argmax()
            A[[i,-1]]=A[[-1,i]]
            c=(A[-1]*pow(int(A[-1,j]),-1,b))%b
            A=A[:-1]
            active=np.flatnonzero(A[:,j])
            for start in range(0,len(active),512):
                k=active[start:start+512]
                A[k]=(A[k]-A[k,j,None]*c[None,:])%b
            assert not A[:,j].any()
            A[:,j]=A[:,-1]
            A=A[:,:-1]
        assert not (A%p).any()
        A=A//p
        b//=p
        vals.append(A.shape[1])
    return vals

if __name__=='__main__':
    for n,p,expected in [(9,3,[39,14]),(16,2,[150,121,71,24]),
                         (25,5,[384,138]),(27,3,[475,293,114])]:
        out=diagonal(n,p)
        print(n,out,flush=True)
        assert out==expected
