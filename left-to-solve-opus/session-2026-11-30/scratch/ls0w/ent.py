import math, itertools, random
def dist(c, p):
    # X = sum c_j B_j, B_j ~ Bern(1-p), c_0=1
    m = {0:1.0}
    for cj in c:
        nm = {}
        for v,w in m.items():
            nm[v] = nm.get(v,0)+w*p
            nm[v+cj] = nm.get(v+cj,0)+w*(1-p)
        m = nm
    return m
def H(c,p):
    return -sum(w*math.log(w) for w in dist(c,p).values() if w>0)
def check(c, grid=400):
    xs=[i/grid for i in range(grid+1)]
    hs=[H(c,x) for x in xs]
    worst=0;wi=None
    for i in range(1,grid):
        d=hs[i-1]-2*hs[i]+hs[i+1]
        if d>worst: worst=d; wi=xs[i]
    return worst,wi
res=[]
# a0=2, a strictly increasing; c_0 = 1 (B_0 contributes 0/1), c_j=a_j-a_{j-1}>=1
for n in range(1,6):
    for incs in itertools.product(range(1,6), repeat=n):
        c=[1]+list(incs)
        w,wi=check(c,200)
        if w>1e-9: res.append((w,c,wi))
res.sort(reverse=True)
print(len(res)); print(res[:20])
