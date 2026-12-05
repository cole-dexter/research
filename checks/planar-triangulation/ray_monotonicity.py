"""Exact checks for the proved cases of ray monotonicity."""
from collections import defaultdict
from fractions import Fraction
from itertools import combinations, product
from math import comb
from random import Random

from check_shared_difference import cross, hull, output, require


def tau(points, polygon, h=1):
    vertices = [(h*x, h*y) for x,y in polygon]
    interior = sum(all(cross(vertices[i-1], vertices[i], a) > 0 for i in range(len(vertices)))
                   for a in points)
    return len(points) + interior - 2


def powers(A, end):
    S = {(0,0)}
    for h in range(1,end+1):
        S = output(S,A)
        yield h,S


def quad(q):
    P = hull(q)
    # Affine relation degree from the diagonal: cofactors of homogeneous sites.
    from math import gcd
    minors = [(-1)**i * cross(*[P[j] for j in range(4) if j != i]) for i in range(4)]
    degree = sum(n for n in minors if n>0)//gcd(*minors)
    prev = 0
    for h,S in powers(set(q),10):
        H = comb(h+3,3) - (comb(h-degree+3,3) if h>=degree else 0)
        t = tau(S,P,h)
        require((len(S),t) == (H,2*H-4*h-2),'quad Hilbert and boundary formulas')
        if h>1:
            require(t*(h-1)**2 >= prev*h*h and ((t*(h-1)**2 == prev*h*h) == (degree==2)),
                    'quad ray and equality')
        prev=t


def pyramid(X):
    A = {(x,0) for x in X} | {(2,1)}
    P = hull(A)
    intervals = {0}
    b = []
    previous = 0
    ap = max(X)-min(X) == (len(X)-1)*min(y-x for x,y in zip(sorted(X),sorted(X)[1:]))
    for h,S in powers(A,7):
        intervals = {x+y for x in intervals for y in X}
        b.append(Fraction(len(intervals)-1,h))
        t = tau(S,P,h)
        require(t == h*b[-1] + 2*sum(j*x for j,x in enumerate(b[:-1],1)),'pyramid rows')
        if h>1:
            require(b[-1]>=b[-2] and t*(h-1)**2>=previous*h*h, 'pyramid ray')
            require((t*(h-1)**2==previous*h*h)==ap,'strict unless arithmetic progression')
        previous=t


def det(p,q):
    return p[0]*q[1]-p[1]*q[0]


def tile_check(A,tiles):
    P = hull(A)
    previous = {}
    for h,S in powers(A,4):
        masses = defaultdict(int)
        for z in S:
            for index,(base,u,v) in enumerate(tiles):
                shifted = (z[0]-h*base[0],z[1]-h*base[1])
                d = det(u,v)
                x,y = Fraction(det(shifted,v),d),Fraction(det(u,shifted),d)
                if 0<=x<=h and 0<=y<=h:
                    masses[index,x%1,y%1] += (1 if x in (0,h) else 2)*(1 if y in (0,h) else 2)
        require(sum(masses.values())==2*tau(S,P,h),'local trapezoidal weights and seams')
        for key,old in previous.items():
            require(masses[key]*(h-1)**2 >= old*h*h,'residue-specific propagation')
        previous = masses


def tile_seeds():
    rng = Random(2411)
    a,b,c = (3,0),(0,3),(3,3)
    base = (0,0)
    for tiles in [[(base,a,b)],[(base,a,b),(a,b,c),(b,a,c)]]:
        corners = {(p[0]+i*u[0]+j*v[0],p[1]+i*u[1]+j*v[1]) for p,u,v in tiles
                   for i,j in product(range(2),repeat=2)}
        P = hull(corners)
        extras = sorted({z for z in product(range(7),repeat=2)
                         if all(cross(P[i-1],P[i],z)>=0 for i in range(len(P)))}-corners)
        for _ in range(8):
            tile_check(corners | set(rng.sample(extras,rng.randrange(len(extras)+1))),tiles)


def precollision(A, end):
    n = len(A)
    P = hull(A)
    faces = [sum(cross(P[i-1],P[i],z)==0 for z in A) for i in range(len(P))]
    prev, steps = 0, 0
    for h,S in powers(A,end):
        H = comb(n+h-1,h)
        if len(S)<H:
            break
        boundary = sum(comb(f+h-1,h) for f in faces)-len(P)
        t = tau(S,P,h)
        require(t == 2*H-boundary-2,'precollision multisets')
        require(t*(h-1)**2>=prev*h*h,'precollision monotonicity')
        prev,steps=t,h
    return steps


def main():
    quads=[q for q in combinations(product(range(3),repeat=2),4) if len(hull(q))==4]
    for q in quads:
        quad(q)
    bases = [(0,*middle,12) for n in range(4) for middle in combinations((1,3,4,5,7,9,11),n)]
    for X in bases:
        pyramid(X)
    tile_seeds()
    checks = [precollision({(0,0),(1,0),(0,1),(41,38),(70,41),(31,42)},6),
              precollision({(0,0),(1,0),(17,0),(0,1),(53,70)},6)]
    require(checks==[6,6], 'sample relation onset')
    A={(0,0),(4,0),(0,4),(1,1)}
    for h,S in powers(A,10):
        require(sum(x%4==1 and y%4==1 for x,y in S)==comb(h+1,2),'upward triangle coset')
    print(f'{len(quads)} quadrilaterals, {len(bases)} pyramids, 16 tiled seeds')
    print(f'Two collision-free samples through degrees {checks}; triangle obstruction through degree 10')


if __name__=='__main__':
    main()
