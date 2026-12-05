"""Independent grid census. Distinct sets, closed supporting-half-plane test."""
from collections import Counter
from functools import reduce
from itertools import combinations, permutations
from math import gcd

def classify(points):
    on_hull=set()
    good=False
    for i,j in combinations(range(6),2):
        xa,ya=points[i]
        xb,yb=points[j]
        det=[(xb-xa)*(y-ya)-(yb-ya)*(x-xa) for x,y in points]
        z=det.count(0)
        if z>=4:return None
        lo,hi=min(det),max(det)
        if lo==0 or hi==0:on_hull.update(k for k,v in enumerate(det) if v==0)
        # The two anchor values are zero, hence the gcd of values equals the gcd of differences.
        if len(set(det))==5 and hi-lo>5*reduce(gcd,det):good=True
    if len(on_hull)<=4:
        assert good,(points,on_hull)
        return 6-len(on_hull)
    return None

types=[tuple(i for i in range(6) if i!=z) for z in range(1,6)]
seen=Counter()
for hs in types:
    for doubled in hs:
        # Sort the two points on the repeated vertical. Assign the four other y's in order.
        xs=(doubled,doubled,*(x for x in hs if x!=doubled))
        for levels in types:
            for d in levels:
                ys=list(levels+(d,))
                for ya,yb in combinations(levels,2):
                    rest=ys.copy();rest.remove(ya);rest.remove(yb)
                    for perm in set(permutations(rest)):
                        v=tuple(zip(xs,(ya,yb,*perm)))
                        n=classify(v)
                        if n:seen[n]+=1
print("distinct grid point sets by number of strict interiors",seen)
assert seen=={2:30340,3:1836}
