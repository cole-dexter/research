"""Optional direct four-copy rational certificate, requiring NumPy."""
from check_bose import matrix_units,reps,psd,key,local_score
from itertools import product,combinations_with_replacement
from pathlib import Path
from fractions import Fraction
from collections import Counter
import json,numpy as np
def main():
    n=4
    data=json.loads(Path(__file__).with_name('bose-ppt4.json').read_text())
    # Normalize the key in all four identical qutrit positions and take the orbit
    # of left and right Bob transpositions and inverse permutations.
    coeff=np.array([data.get(key(t),0) for t in product(range(6),repeat=n+1)],dtype=np.int64)
    for s in [None,0,2]:
        B={d:matrix_units(d,s) for d in (2,3)}
        rep={d:[np.array(z,dtype=np.int64) for z in reps(d,s,B[d])] for d in B}
        ok=[]
        for r in rep[2]:
            for others in combinations_with_replacement(rep[3],n):
                basis=r
                for v in others:
                    basis=np.einsum('aij,bkl->abikjl',basis,v).reshape(len(basis)*6,len(basis[0])*len(v[0]),-1)
                # Each contribution is bounded in absolute value; test beforehand
                # that the integer dot product cannot overflow.
                bound=max(map(abs,coeff.tolist()))*len(coeff)*np.amax(abs(basis)).item()
                assert bound < (1<<63)
                M=np.einsum('i,ijk->jk',coeff,basis)
                result,rank=psd(M.tolist());assert result,(s,r.shape,[t.shape for t in others])
                ok.append((len(M),rank))
        print('cut',s,'verified blocks',len(ok),'ranks',Counter(ok),flush=True)
        if s==0:
            ts=list(product(range(6),repeat=n+1))
            def val(v):
                return sum(int(w)*np.prod([v[d][p] for d,p in zip([2]+[3]*n,t)]).item() for w,t in zip(coeff,ts))
            tr=val({d:[sum(M[i][i] for i in range(len(M))) for M in bs] for d,bs in B.items()})
            nu=val({d:[local_score(d,M,d==2) for M in bs] for d,bs in B.items()})
            assert tr>0 and nu<0
            print('direct normalized four-copy value',Fraction(nu,tr), 'float',nu/tr,flush=True)
if __name__=='__main__':main()
