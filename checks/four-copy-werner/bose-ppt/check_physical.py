"""Independent sparse-physical-space check of the 18*18*18 certificate.

Requires NumPy and SciPy only for exact int64 sparse sums and connected
components. The PSD checks use arbitrary-precision Python integers.
"""
from itertools import permutations,product
from pathlib import Path
from functools import reduce
from math import gcd
import json, numpy as np
from scipy import sparse as s
from scipy.sparse.csgraph import connected_components
from fractions import Fraction as F
from collections import Counter
P=list(permutations(range(3)))
def gen(d,p):
    pos=np.arange(d**3).reshape(d,d,d).transpose(p).ravel()
    return s.coo_matrix((np.ones(d**3,dtype='int64'),(np.arange(d**3),pos)),shape=(d**3,d**3)).tocsr()
def swapmat(D):
    ids=np.arange(D**3).reshape((D,)*3).transpose(0,2,1).ravel()
    return ids
D=18
def perm_global(t):
    a=reduce(lambda x,y:s.kron(x,y,format='csr'),(gen(d,p) for d,p in zip([2,3,3],t)))
    # Within each effective particle, combine the qubit and two qutrits.
    reorder=np.arange(D**3).reshape(2,2,2,3,3,3,3,3,3).transpose(0,3,6,1,4,7,2,5,8).ravel()
    return a[reorder][:,reorder]
def pt(X,q):
    X=X.tocoo()
    i=list(np.unravel_index(X.row,(D,)*3));j=list(np.unravel_index(X.col,(D,)*3))
    i[q],j[q]=j[q],i[q]
    M=s.coo_matrix((X.data,(np.ravel_multi_index(i,(D,)*3),np.ravel_multi_index(j,(D,)*3))),shape=X.shape).tocsr()
    M.eliminate_zeros()
    return M
def is_psd(B):
    # Fraction-free elimination, using leading nonzero diagonal after every step.
    A=np.array(B,dtype=object)
    while len(A):
        d=np.diag(A)
        if min(d)<0:return False
        pos=np.flatnonzero(d)
        if not len(pos):return not A.any()
        k=pos[0]; others=np.delete(np.arange(len(A)),k); col=A[others,k]
        A=d[k]*A[np.ix_(others,others)]-np.outer(col,col)
        div=reduce(gcd,A.ravel(),0)
        if div>1:A//=div
    return True
def main():
    data=json.loads(Path(__file__).with_name('bose-ppt2.json').read_text())
    T=s.csr_matrix((D**3,D**3),dtype='int64');S=swapmat(D)
    # Accumulate each coefficient times the DISTINCT permutations of its orbit.
    for name,k in data.items():
        raw=set()
        for indices in {tuple(map(int,name)),(int(name[0]),int(name[2]),int(name[1]))}:
            G=perm_global([P[p] for p in indices])
            for A in [G,G.T.tocsr()]:
                for B in [A,A[S]]:
                    for C in [B,B[:,S]]:
                        raw.add(C.indices.tobytes()) # permutation CSR, one unit per row
        for mem in raw:
            indices=np.frombuffer(mem,dtype='int32')
            T+=s.coo_matrix((np.full(D**3,k,dtype='int64'),(np.arange(D**3),indices)),shape=T.shape).tocsr()
    X=pt(T,0)
    assert (X-X[S]).nnz==0 and (X-X[:,S]).nnz==0
    for name,M in [('X',X),('X^(T_A)',pt(X,0)),('X^(T_B1)',pt(X,1))]:
        assert (M-M.T).nnz==0
        num, labels=connected_components(M,directed=False)
        distinct=set();sizes=Counter()
        for i in range(num):
            ids=np.flatnonzero(labels==i);B=M[ids][:,ids].toarray();sizes[len(ids)]+=1
            key=B.tobytes()
            if key in distinct:continue
            assert is_psd(B),(name,i,len(ids))
            distinct.add(key)
        print(name,'components',dict(sizes),'distinct raw blocks',len(distinct),flush=True)
    E=X.tocoo();i,j=np.unravel_index(E.row,(D,)*3),np.unravel_index(E.col,(D,)*3)
    mask=(i[2]==j[2]);f=np.ones(len(E.data),dtype='int64')
    for k,d in [(0,2),(1,3),(2,3)]:
        a,b,c,e=[np.unravel_index(z,(2,3,3))[k] for z in [i[0],i[1],j[0],j[1]]]
        om=(a==b)&(c==e)
        f*=om if k==0 else 2*((a==c)&(b==e))-om
    val=F(int(E.data[mask]@f[mask]),int(X.diagonal().sum()))
    assert val==F(-296444357,2794877912)
    print('exact normalized value',val)
if __name__=='__main__':main()
