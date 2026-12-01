"""Verify exact symmetric-extension obstructions for the four-qutrit charge line.

Run alongside bose_ppt_marginal.json with Python 3 and NumPy. The certificates
use integer Fourier kernels and rational arithmetic. No SDP solver is needed.
"""
from fractions import Fraction as F
from itertools import product
from math import isqrt, lcm
from pathlib import Path
import json
import numpy as np


def labels_and_orbits():
    words = np.array(list(product(range(3), repeat=3)), dtype=np.int64)
    six = np.array(list(product(range(3), repeat=6)), dtype=np.int64)
    codes, keys, signs = [], {}, []
    for w in six.tolist():
        u, v = w[:3],w[3:]
        shifts = u + [-sum(u)]
        clocks = [a-sum(v) for a in v+[0]]
        # Physical permutations and all GL(2,3) matrices fixing (1,0).
        key = min(tuple(sorted(((x+a*y)%3,(b*y)%3) for x,y in zip(shifts,clocks)))
                  for a in range(3) for b in (1,-1))
        codes.append(keys.setdefault(key,len(keys)))
        signs.append([F(-1,2)**sum((x+j)%3==0 and y%3==0 for x,y in zip(shifts,clocks))
                      for j in range(3)])
    return words,six,np.array(codes),signs


def fourier_codes(six):
    return ((six[:,:3]@six[:,3:].T-six[:,3:]@six[:,:3].T)%3).astype(np.int8)


def symmetrize(real, imag, ids, codes):
    # Inputs give g on ids in the integer basis 1, i sqrt(3). Outside ids g=0.
    # Return 54*(I+F)g with F the symplectic Fourier involution.
    assert len(real)==len(imag)==len(ids) and max(map(abs,real+imag))<=2000
    r, j = np.asarray(real,dtype=np.int64),np.asarray(imag,dtype=np.int64)
    phase = codes[:,ids]
    cos2, sin2 = np.array([2,-1,-1])[phase], np.array([0,1,-1])[phase]
    a,b = cos2@r-3*(sin2@j), sin2@r+cos2@j
    a[ids] += 54*r
    b[ids] += 54*j
    return a,b


def positive_definite(matrix):
    """Bareiss elimination: pivots are exact leading principal minors."""
    m = [row.copy() for row in matrix]
    last = 1
    for i in range(len(m)):
        pivot = m[i][i]
        assert pivot>0
        for j in range(i+1,len(m)):
            for k in range(i+1,len(m)):
                num = pivot*m[j][k] - m[j][i]*m[i][k]
                assert num%last==0
                m[j][k]=num//last
        last=pivot


def check():
    words,six,orbits,energies=labels_and_orbits()
    codes=fourier_codes(six)
    d=27
    # The minimum-energy orbit of twelve Weyls consists of shifts with
    # physical entries a permutation of (+1,-1,0,0) and zero clock.
    ids=np.array([i for i,(a,b,c) in enumerate(energies) if (a+b+4*c)/6 == F(-3,8)])
    assert len(ids)==12
    ar,ai=symmetrize([1]*12,[0]*12,ids,codes)
    e=[int(a)**2+3*int(b)**2 for a,b in zip(ar,ai)]
    hs=[sum(w*t[i] for w,t in zip(e,energies))/sum(e) for i in range(3)]
    assert hs==[F(27,104),F(-27,104),F(-27,104)]
    print("Twelve-mode seed: charged expectations",*hs,"; mixture =", (hs[0]+hs[1]+4*hs[2])/6)

    data=json.loads(Path(__file__).with_name('bose_ppt_marginal.json').read_text())
    ids=np.array(data['labels'],dtype=int)
    assert len(set(ids))==len(ids) and min(ids)>=0 and max(ids)<729
    weights=data['weights'];rays=data['rays']
    assert len(weights)==len(rays)+1 and min(weights)>0
    orbit_counts=np.bincount(orbits).tolist()
    # The last component is maximally mixed on AB and has a symmetric extension.
    masses=[F(weights[-1]*n,729) for n in orbit_counts]
    for wt,(r,j) in zip(weights,rays):
        a,b=symmetrize(r,j,ids,codes)
        counts=[0]*len(orbit_counts)
        for orbit,ar,ai in zip(orbits,a,b):
            counts[int(orbit)]+=int(ar)**2+3*int(ai)**2
        norm=sum(counts)
        assert norm>0
        for i,n in enumerate(counts):
            masses[i]+=F(wt*n,norm)
    probs=[masses[int(o)]/(orbit_counts[int(o)]*sum(weights)) for o in orbits]
    assert sum(probs)==1 and min(probs)>0
    den=lcm(*(p.denominator for p in probs))
    nums=[int(p*den) for p in probs]
    raw=F(sum(n*int(32*(a+b+4*c)/6) for n,(a,b,c) in zip(nums,energies)),32*den)
    assert raw < F(-1,10000)
    index={tuple(w):i for i,w in enumerate(words)}
    mat=[[0]*d for _ in words]
    for u in range(d):
        for v in range(d):
            n=nums[d*u+v]
            assert n==nums[d*u+index[tuple(-words[v]%3)]]
            for i,w in enumerate(words):
                wp=(words[u]-w)%3
                phase=int(words[v]@(w-wp))%3
                mat[i][index[tuple(wp)]]+=n*(2,-1,-1)[phase]
    assert mat==[list(col) for col in zip(*mat)]
    positive_definite(mat)

    scale=10**5
    hi=0
    for row in codes:
        m=[0,0,0]
        for k,n in zip(row,nums):
            m[int(k)]+=n
        sq=sum(n*n for n in m)-sum(m[i]*m[(i+1)%3] for i in range(3))
        q=isqrt(sq*scale**2)
        hi+=q+(q*q!=sq*scale**2)
    bound=F(hi,scale*den)
    assert bound < 12
    print("Bose extension with strictly PPT marginal: residual expectation",
          f"{float(raw):.12f}, exactly below -1/10000; CCNR sum < 12.")


if __name__=='__main__':
    check()
