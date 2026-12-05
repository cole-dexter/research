"""Independent finite geometry stress test. Run with Python 3, standard library."""
from collections import Counter
from functools import lru_cache
from itertools import combinations, product

def cross(a, b, c):
    return (b[0]-a[0])*(c[1]-a[1]) - (b[1]-a[1])*(c[0]-a[0])

@lru_cache(None)
def geometry(points):
    pts = sorted(points)
    def half(seq):
        chain = []
        for p in seq:
            while len(chain) >= 2 and cross(chain[-2], chain[-1], p) <= 0:
                chain.pop()
            chain.append(p)
        return chain
    hull = half(pts)[:-1] + half(reversed(pts))[:-1]
    if len(hull) < 3:
        return 0, 2*(len(pts)-1), frozenset()
    edges = list(zip(hull, hull[1:]+hull[:1]))
    interior = frozenset(p for p in pts if all(cross(a,b,p)>0 for a,b in edges))
    return len(pts)+len(interior)-2, len(pts)-len(interior), interior

def plus(a,b):
    return frozenset((p+x,q+y) for p,q in a for x,y in b)

def check_grid(coords):
    grid = list(product(coords, repeat=2))
    sets = [frozenset(c) for n in range(3, len(grid)+1) for c in combinations(grid,n)
            if geometry(frozenset(c))[0]>0]
    counts = Counter()
    for i, a in enumerate(sets):
        s, ba, ia = geometry(a)
        for b in sets[i:]:
            t, bb, ib = geometry(b)
            total, bc, ic = geometry(plus(a,b))
            x = total-s-t
            assert x>=0 and x*x>=4*s*t
            counts['pairs'] += 1
            counts['equality'] += (x*x==4*s*t)
            for h, base, ip, sh, tb, bh, bbase, ih in [(a,b,ib,s,t,ba,bb,ia),(b,a,ia,t,s,bb,ba,ib)]:
                if not ip:
                    continue
                tp, bp, _ = geometry(ip)
                cp = plus(h,ip)
                tsum, bsum, _ = geometry(cp)
                w = tsum-sh-tp
                excess = bc-bh-bbase
                subexcess = bsum-bh-bp
                assert cp<=ic and min(excess,subexcess)>=0
                assert x-w==2*bh+2*(len(ic)-len(cp))+excess+subexcess
                counts['directed peeling checks'] += 1
                if ih:
                    continue
                A, D = x*x-4*sh*tb, w*w-4*sh*tp
                B = x*w-4*sh*(2*len(ip)-2)
                assert min(x,w,A,D)>=0 and (B>=0 or A*D>=B*B)
                counts['terminal edges'] += 1
    return counts

if __name__ == '__main__':
    for coords in [(0,1,2),(0,1,5)]:
        geometry.cache_clear()
        print(coords, dict(check_grid(coords)), flush=True)
