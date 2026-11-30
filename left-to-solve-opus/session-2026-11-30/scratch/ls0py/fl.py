import itertools, math, sys
from functools import reduce
def test(k,lmax):
    worst=None
    for l in range(k-1,lmax+1):
        bound = l+k-2 if l<=2*k-5 else 3*k-7
        for mid in itertools.combinations(range(1,l),k-2):
            A=(0,)+mid+(l,)
            if reduce(math.gcd,A)!=1: continue
            s=set()
            for i in range(k):
                ai=A[i]
                for j in range(i+1,k): s.add(ai+A[j])
            if len(s)<bound:
                print("COUNTEREX",k,l,A,len(s),bound); return
    print("ok",k,lmax)
test(int(sys.argv[1]),int(sys.argv[2]))
