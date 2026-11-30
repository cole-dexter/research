import numpy as np, sys
M = int(sys.argv[1])
table = [(2,1,1,1,2),(2,1,1,2,3),(2,1,1,2,4),(3,1,1,1,3),(3,1,1,1,6),(3,1,1,3,3),(3,1,1,3,9),(3,1,1,6,9),
 (3,2,1,1,3),(3,2,1,1,6),(3,2,2,3,3),(5,1,1,2,5),(5,1,1,5,10),(5,2,1,2,5),(5,3,1,2,5),(5,4,1,2,5),(5,4,1,5,10),
 (7,1,1,2,7),(7,1,1,7,14),(7,2,1,2,7),(7,3,1,2,7),(101,98,1,2,101)]
cache = {}
def R2(a,b):
    if (a,b) in cache: return cache[(a,b)]
    r = np.zeros(M+1, dtype=bool)
    u = 0
    while a*u*u <= M:
        v = np.arange(0, int(np.sqrt((M - a*u*u)/b))+2)
        vals = a*u*u + b*v*v
        vals = vals[vals <= M]
        r[vals] = True
        u += 1
    cache[(a,b)] = r
    return r
for (p,l,a,b,c) in table:
    r = R2(a,b)
    cand = np.arange(l, M+1, p)
    w = 0
    while len(cand) and c*w*w <= M:
        s = cand - c*w*w
        ok = (s >= 0)
        rep = np.zeros(len(cand), dtype=bool)
        rep[ok] = r[s[ok]]
        cand = cand[~rep]
        w += 1
    print((p,l,a,b,c), "unrepresented up to", M, ":", cand[:10])
