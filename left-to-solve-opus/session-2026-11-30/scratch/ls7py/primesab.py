import numpy as np, math, sys
from sympy import primerange
A = int(sys.argv[1]); B = int(sys.argv[2])
LIM = A*B
sieve = np.ones(LIM+1, dtype=bool); sieve[:2]=False
for i in range(2,int(LIM**0.5)+1):
    if sieve[i]: sieve[i*i::i]=False
pc = np.cumsum(sieve)
worst_lo = (9,None); worst_hi=(0,None)
viol=[]
for a in range(3, A+1):
    for b in range(a+1, B+1):
        if math.gcd(a,b)!=1: continue
        s = a*b-a-b
        # T(a,b) membership up to s: m representable iff exists x: m - a x >= 0 and divisible by b
        rep = np.zeros(s+1, dtype=bool)
        for y in range(0, s//b+1):
            rep[y*b::a] = True  # m = b*y + a*x
        # careful: rep[y*b::a] sets indices b*y + a*k
        piab = int(np.count_nonzero(rep & sieve[:s+1]))
        ps = int(pc[s])
        if ps==0: continue
        ratio = piab/ps
        if ratio < worst_lo[0]: worst_lo=(ratio,(a,b,piab,ps))
        if ratio > worst_hi[0]: worst_hi=(ratio,(a,b,piab,ps))
        if 66*piab < 13*ps or 2*piab > ps: viol.append((a,b,piab,ps))
print('min ratio',worst_lo,'13/66=',13/66)
print('max ratio',worst_hi)
print('violations',len(viol),viol[:20])
