"""Exact cubic determinant for all no-line supports of 3×3 Weyl matrices."""

from collections import Counter, defaultdict
from itertools import combinations, permutations, product

points = tuple(product(range(3), repeat=2))
# A coefficient of w^k is represented by its two integral coordinates
# in 1,w, where w²+w+1=0.
roots = [(1,0),(0,1),(-1,-1)]
poly = defaultdict(lambda: [0,0])
for perm in permutations(range(3)):
    sgn = (-1)**sum(perm[i]>perm[j] for i,j in combinations(range(3),2))
    # The row i, column perm[i] entry of X^a Z^b is
    # 1_{i=perm[i]+a} * w^(b*perm[i]).
    for bs in product(range(3), repeat=3):
        monomial = tuple(sorted(((i-perm[i])%3,bs[i]) for i in range(3)))
        re, im = roots[sum(b*j for b,j in zip(bs,perm)) % 3]
        poly[monomial][0] += sgn*re
        poly[monomial][1] += sgn*im
poly = {a:tuple(b) for a,b in poly.items() if b!=[0,0]}
lines = {q for q in combinations(points,3) if all(sum(u[i] for u in q)%3==0 for i in range(2))}
assert len(lines)==12
assert set(poly)=={(p,p,p) for p in points}|lines
assert all(poly[p,p,p]==(1,0) for p in points)
assert all(sum(x*x for x in (poly[l][0],poly[l][1]))-poly[l][0]*poly[l][1]==9 for l in lines)
counts=Counter()
for size in range(10):
    for S in combinations(points,size):
        if any(set(q)<=set(S) for q in lines): continue
        counts[size]+=1
        assert {m:c for m,c in poly.items() if set(m)<=set(S)}=={(p,p,p):(1,0) for p in S}
assert dict(counts)=={0:1,1:9,2:36,3:72,4:54}
print("Nonzero cubic monomials:", len(poly), "Cubes: 9, lines: 12")
print("No-line supports by size:",dict(counts), "Total:",sum(counts.values()))
