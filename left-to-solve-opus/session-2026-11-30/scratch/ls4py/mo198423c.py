import itertools, sys
from fractions import Fraction
from math import comb
exec(open('/tmp/claude-0/wf/scratch/ls4py/mo198423.py').read().split('worst=None')[0])
import random
for k in [3,4]:
    res=[]
    rng = range(2,9) if k==3 else range(2,5)
    for N in rng:
        Bs=matrices_with_margins(k,N)
        for M in range(1,N):
            for B in Bs:
                if all(x in (0,N) for row in B for x in row): continue
                l,r=lhs_rhs(k,M,N,B)
                res.append((l/r,M,N,B))
                if l<r: print("COUNTER",k,M,N,B)
    res.sort(key=lambda t:t[0])
    print(k,[ (float(a),b,c,d) for a,b,c,d in res[:5]])
