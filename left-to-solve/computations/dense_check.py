"""A second check for n=16 using unreduced powers and dense elimination."""
import numpy as np
from cayley_flows import power_columns, compute

def iterative(n):
    assert n & (n-1)==0
    r=n*n+1
    A=np.fromiter((x%n for row in power_columns(n) for x in row),dtype=np.uint8).reshape((-1,r))
    assert A.shape==(n*n*(r+1),r)
    b=n
    counts=[]
    while b>1:
        j=0
        while j<A.shape[1]:
            mask=A[:,j] & 1
            if not mask.any():
                j+=1
                continue
            i=mask.argmax()
            A[[i,-1]]=A[[-1,i]]
            pivot=A[-1].copy()
            pivot*=pow(int(pivot[j]),-1,b)
            A=A[:-1]
            for a in range(0,A.shape[0],1024):
                B=A[a:a+1024]
                B-=B[:,j:j+1]*pivot[None,:]
            # Swap the vanishing column out, postponing reduction mod b until stage end.
            assert not (A[:,j]%(b)).any()
            A[:,j]=A[:,-1]
            A=A[:,:-1]
        assert not (A&1).any()
        A=(A%b)//2
        b//=2
        counts.append(A.shape[1])
    return counts

if __name__=='__main__':
    for n in (4,8,16):
        res=iterative(n)
        _,other=compute(n)
        print(n,res,other)
        assert res==other[2]
