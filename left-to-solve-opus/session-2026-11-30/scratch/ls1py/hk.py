# Check Hejda-Kala table entries: does a u^2+b v^2+c w^2 represent all p x + l for x up to N?
import math, sys
table = [(2, 1, 1, 1, 2), (2, 1, 1, 2, 3), (2, 1, 1, 2, 4),
   (3, 1, 1, 1, 3), (3, 1, 1, 1, 6), (3, 1, 1, 3, 3), (3, 1, 1, 3, 9), (3, 1, 1, 6, 9),
   (3, 2, 1, 1, 3), (3, 2, 1, 1, 6), (3, 2, 2, 3, 3),
   (5, 1, 1, 2, 5), (5, 1, 1, 5, 10), (5, 2, 1, 2, 5), (5, 3, 1, 2, 5),
   (5, 4, 1, 2, 5), (5, 4, 1, 5, 10),
   (7, 1, 1, 2, 7), (7, 1, 1, 7, 14), (7, 2, 1, 2, 7), (7, 3, 1, 2, 7),
   (101, 98, 1, 2, 101)]
N = int(sys.argv[1]) if len(sys.argv)>1 else 200000
for (p,l,a,b,c) in table:
    M = p*N + l
    rep = bytearray(M+1)
    # values of a u^2 + b v^2
    ab = []
    u=0
    while a*u*u <= M:
        v=0
        while a*u*u+b*v*v <= M:
            ab.append(a*u*u+b*v*v); v+=1
        u+=1
    abset = bytearray(M+1)
    for s in ab: abset[s]=1
    w=0
    import numpy as np
    A = np.frombuffer(bytes(abset),dtype=np.uint8).copy()
    R = np.zeros(M+1,dtype=np.uint8)
    while c*w*w <= M:
        sh = c*w*w
        R[sh:] |= A[:M+1-sh]
        w+=1
    idx = np.arange(l, M+1, p)
    bad = idx[R[idx]==0]
    print((p,l,a,b,c), "fails:", bad[:10])
