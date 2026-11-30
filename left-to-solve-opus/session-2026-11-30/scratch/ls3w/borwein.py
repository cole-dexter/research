import sys
from functools import lru_cache
from math import gcd
@lru_cache(None)
def gauss(n, r):
    # returns tuple of coefficients
    if n == 0:
        return (1,) if r == 0 else ()
    if r == 0:
        return (1,)
    a = gauss(n-1, r)
    b = gauss(n-1, r-1)
    sh = max(n-1-(r-1), 0)  # n - r in recurrence with n:=n-1, r:=r-1 => (n-1) - (r-1)
    L = max(len(a), len(b)+sh)
    out = [0]*L
    for i,c in enumerate(a): out[i]+=c
    for i,c in enumerate(b): out[i+sh]+=c
    while out and out[-1]==0: out.pop()
    return tuple(out)
def gaussAt(n, r):
    if r < 0: return ()
    return gauss(n, r)
def tonat(x): return x if x > 0 else 0
def borwein(K,i,N,M,aK,bK,aI,bI):
    B = N+M+1
    tK = aK+bK; tI = aI+bI
    poly = {}
    neg_exp = False
    for j in range(-B, B+1):
        e1 = j*(tK*j + bK - tI)
        e2 = tK*j*j + (bK+tI)*j + bI
        lower = M - K*j
        g1 = gaussAt(M+N, lower)
        g2 = gaussAt(M+N, lower - i)
        if (e1 < 0 and g1) or (e2 < 0 and g2): neg_exp = True
        for d,c in enumerate(g1): poly[tonat(e1)+d] = poly.get(tonat(e1)+d,0)+c
        for d,c in enumerate(g2): poly[tonat(e2)+d] = poly.get(tonat(e2)+d,0)-c
    return poly, neg_exp
Kmax = int(sys.argv[1]); NMmax = int(sys.argv[2])
bad = 0; tested = 0; negs = 0
for K in range(2, Kmax+1):
    for i in range(1, K):
        step = K // gcd(K, i)
        for aK in range(0, K*(K-1)+1, step):
            for bK in range(0, K*(K-1)+1 - aK, step):
                if not (K <= aK + bK <= K*(K-1)): continue
                if K == 4 and i == 2 and not (K < aK+bK < K*(K-1)): continue
                aI = aK*i//K; bI = bK*i//K
                for N in range(0, NMmax+1):
                    for M in range(0, NMmax+1):
                        gap = K*(N - M + i)
                        if not (bK <= gap and gap + aK <= K*K): continue
                        tested += 1
                        p, ne = borwein(K,i,N,M,aK,bK,aI,bI)
                        if ne: negs += 1
                        m = min(p.values()) if p else 0
                        if m < 0:
                            bad += 1
                            if bad <= 20:
                                print("NEG", dict(K=K,i=i,N=N,M=M,aK=aK,bK=bK,aI=aI,bI=bI), "negexp", ne, sorted((d,c) for d,c in p.items() if c<0)[:5])
print("tested", tested, "bad", bad, "negexp-cases", negs)
