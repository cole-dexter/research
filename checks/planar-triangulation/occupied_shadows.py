"""Verify the occupied-shadow comparator, all representative channels, and actual sums."""
from itertools import combinations
from math import isqrt

def require(value):
    if not value:
        raise ArithmeticError('failed exact comparison')

def site_bins(l, d):
    classes = []
    for j in range(d):
        alpha = (j, (-2*j) % d, j)
        rank = l - sum(alpha)//d
        values = set()
        for x in range(rank+1):
            for y in range(rank-x+1):
                n = (x,y,rank-x-y)
                values.add(tuple(d*v+a for v,a in zip(n,alpha)))
        classes.append(values)
    return classes

def corner_bound(n):
    g = (1 + isqrt(1+8*n))//2
    if g*(g-1) < 2*n:
        g += 1
    return n+g

def triangle(L):
    return {(x, y) for x in range(L+1) for y in range(L+1-x)}


def anchored(X, L):
    result = X | {(x+1,y) for x,y in X} | {(x,y+1) for x,y in X}
    result.update([(0,0),(L+1,0),(0,L+1)])
    return result


def verify_anchors():
    cases = iterates = 0
    for L in range(5):
        ambient = sorted(triangle(L))
        for size in range(1, len(ambient)):
            for subset in combinations(ambient, size):
                X = set(subset)
                Y = anchored(X,L)
                g = len(Y)-size
                require(2*size <= g*(g-1)-2)
                cases += 1
                if L <= 3:
                    for k in (1,2,3):
                        lhs = 2*(len(Y)-size)-k*k
                        require(lhs > 0 and lhs*lhs >= k*k*(8*size+9))
                        iterates += 1
                        Y = anchored(Y,L+k)
    return cases, iterates


def verify(d,l,balanced=False,verbose=False):
    q = (d-3)//4
    require(d==4*q+3 and q>=7 and l>=12)
    m = [8+(j<q)-(j>=d-q) if not balanced else 8 for j in range(d)]
    size = [x*(x+1)//2 for x in m]
    a = site_bins(1,d)
    full = site_bins(l,d)
    output = [set() for j in range(d)]
    b = []
    for j,S in enumerate(full):
        must = {p for p in S if max(p)==l*d}
        inner = sorted((p for p in S if min(p)>0),
                       key=lambda p:(p[0],p[1],p[2]))
        take = size[j]-len(must)
        require(0<=take<=len(inner))
        b.append(must|set(inner[:take]))
    def counts(S):
        return len(S), sum(min(p)>0 for p in S)
    n = [counts(S) for S in b]
    require(n[0]==(size[0],size[0]-3))
    require(all(n[j]==(size[j],size[j]) for j in range(1,d)))
    # In these primitive triangles only the zero class has physical boundary.
    # Bound every corrected radius between 7.50 and 9.61 using squares.
    marked = 0
    for j in range(d):
        for kind, x in enumerate(n[j]):
            eligible = j <= (d-1)//2 and (j != 0 or kind == 0)
            if eligible:
                require(x < counts(full[j])[kind])
            marked += eligible
            four_v_squared = 8*x + 1 + 8*eligible
            require(4*750**2 <= 100**2*four_v_squared <= 4*961**2)
    require(marked == d and (961-750)**2 < 5*100**2)
    seeds = [set() for j in range(d)]
    for j,Y in enumerate(a):
        for p in b[0]:
            if max(p)==l*d:
                seeds[j].update(tuple(x+y for x,y in zip(p,v)) for v in Y)
    lower = [[corner_bound(n[j][s]) for s in (0,1)] for j in range(d)]
    # Distinct noncorner degree-one representatives give complete, known
    # cardinality in both the whole and interior channels, including all carries.
    for h, Y in enumerate(a):
        if not Y:
            continue
        for j, X in enumerate(b):
            z=(j+h)%d
            added = {tuple(x+y for x,y in zip(p,v)) for v in Y for p in X}
            output[z].update(added)
            if h:
                # The one representative has strictly positive coordinates.
                require(len(Y)==1 and min(next(iter(Y)))>0 and counts(added)==(size[j],)*2)
                lower[z]=[max(x,nj) for x,nj in zip(lower[z], counts(added))]
    for j in range(d):
        lower[j]=[max(x,y) for x,y in zip(lower[j],counts(seeds[j]))]
        require(lower[j]==[x+m[j]+1 for x in n[j]])
    t = sum(sum(x) for x in n)-2
    predicted = sum(sum(x) for x in lower)-2
    actual = sum(sum(counts(S)) for S in output)-2
    for Z,Y in zip(lower,output):
        require(all(x<=y for x,y in zip(Z, counts(Y))))
    scalar_slack = (predicted-t-d)**2-4*d*t
    actual_slack = (actual-t-d)**2-4*d*t
    require(actual-t-d>0 and actual_slack>0)
    expected = d*(d+20-(0 if balanced else 8*q))
    require(scalar_slack==expected and (scalar_slack>0)==balanced)
    if verbose:
        print('d, l, input count, scalar sum count, actual sum count, scalar and actual squared slack',d,l,t,predicted,actual,scalar_slack,actual_slack)
    return scalar_slack

if __name__ == '__main__':
    print('Nonempty proper anchor tests and iterated tests:', verify_anchors())
    for q in range(7,17):
        for balanced in (False,True):
            verify(4*q+3,12,balanced,q==7)
    print('20 exact mixed-channel and physical sumset examples verified')
