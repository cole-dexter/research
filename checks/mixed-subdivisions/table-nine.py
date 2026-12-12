"""Paper II, nine-site example. Enumerate possible A-marginals of a 9-cell solution.

Use the monotone-path necessary condition from slicing at small A weight.
There are at most nine steps from each anchor, so every available site
above the anchor must occur on each path to attain nine. Thus the paths
are forced. Candidate pure A triangles must be empty and the tetrahedra
must intersect those path tetrahedra and each other on common faces.
"""
from itertools import combinations
from pathlib import Path
from runpy import run_path
from functools import cache

A=[(60,0),(-30,52),(-30,-52),(19,5),(-14,14),(-5,-19)]
B=[(10,1),(-6,8),(-4,-9)]
P=[(x,y,0) for x,y in A]+[(x,y,1) for x,y in B]
v=run_path(str(Path(__file__).with_name('two-paths.py')))
def det(a,b,c):
    x,y=A[a]; u,w=A[b]; r,s=A[c]
    return (u-x)*(s-y)-(w-y)*(r-x)
assert all(det(*t) for t in combinations(range(6),3))
assert all(det(i,(i+1)%3,j)>0 for i in range(3) for j in range(3,6))
def empty(t):
    a,b,c=t
    return all(min(det(a,b,j),det(b,c,j),det(c,a,j))<0<
               max(det(a,b,j),det(b,c,j),det(c,a,j))
               for j in range(6) if j not in t)
candidates=[t+(i,) for t in combinations(range(6),3) if empty(t) for i in (6,7,8)]
@cache
def compatible(t,u):
    # Weak separating planes provide certificates. Enumerate all facet
    # directions of the difference polytope via pairs of edge directions.
    # If this fails, fall back to exact intersection vertices.
    try:
        v['check_intersection'](t,u,P)
        return True
    except AssertionError:
        return intersect(t,u)=={P[i] for i in set(t)&set(u)}
ix=run_path(str(Path(__file__).with_name('seven-points.py')))
intersect=ix['intersection_vertices']
intersect.__globals__['POINTS']=dict(enumerate(P))
orders=[]
for k in range(3):
    x,y=B[k-2]; u,w=B[k-1]
    values=[(w-y)*a+(x-u)*b for a,b in A]
    assert len(set(values))==6
    orders.append(sorted(range(6),key=values.__getitem__))
def search(cur,remaining):
    if len(cur)==7:
        yield cur
    elif len(cur)+len(remaining)>=7:
        for i,t in enumerate(remaining):
            yield from search(cur+[t],[u for u in remaining[i+1:] if compatible(t,u)])
marginals=set()
solutions={}
for a in range(6):
    paths=[o[o.index(a):] for o in orders]
    count=sum(len(path)-1 for path in paths)
    print("Anchor",a,"path ceiling",count)
    assert count<=9
    if count<9:
        continue
    fixed=[(a,6,7,8)]
    for k,path in enumerate(paths):
        for i,j in zip(path,path[1:]):
            fixed.append(tuple(sorted((i,j,6+(k+1)%3,6+(k+2)%3))))
    assert all(compatible(t,u) for t,u in combinations(fixed,2))
    left=[t for t in candidates if all(compatible(t,u) for u in fixed)]
    for sol in search([],left):
        assert sum(v['volume6'](*(P[i] for i in T)) for T in sol+fixed)==v['hull_volume6'](P)
        marginals.add(tuple(sorted(t[:3] for t in sol)))
        solutions[tuple(sorted(t[:3] for t in sol))] = sol+fixed
print("Number of distinct marginal triangulations:",len(marginals))
assert len(marginals)==8
def strict_lower(t,h):
    D=det(*t)
    for i in range(6):
        if i in t:
            continue
        weighted=sum(h[j]*det(*(t[:k]+(i,)+t[k+1:])) for k,j in enumerate(t))
        if D*(D*h[i]-weighted)<=0:
            return False
    return True
h=[0,0,0,-1,-1,-1]
faces=tuple(t for t in combinations(range(6),3) if strict_lower(t,h))
assert faces in marginals
print("A regular marginal has A heights",h)
print("Compatible 9-cell subdivision", ' '.join(''.join(map(str,t)) for t in solutions[faces]))

# Independent regular lower witness for eight mixed cells on the same sites.
hA=[16,5,9,0,2,1]
paths=[]
for k in range(3):
    x,y=B[k-2]; u,w=B[k-1]
    scores=[(w-y)*a+(x-u)*b for a,b in A]
    changes=[]
    from fractions import Fraction
    for i,j in combinations(orders[k],2):
        t=Fraction(hA[j]-hA[i],scores[j]-scores[i])
        if t<=0:
            continue
        costs=[v-t*p for v,p in zip(hA,scores)]
        if costs[i]==min(costs):
            assert costs.count(costs[i])==2
            changes.append((t,i,j))
    path=[hA.index(min(hA))]
    for _,i,j in sorted(changes):
        assert path[-1]==i
        path.append(j)
    paths.append(path)
assert paths==[[3,5,4,1,2],[3,5,2,0],[3,1]]
print("Eight regular crossings on paths",paths)
