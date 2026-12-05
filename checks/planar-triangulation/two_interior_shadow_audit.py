"""Reconstruct the finite Gardner–Gronchi ranges using a sorted tetrahedron."""
from itertools import product
from math import isqrt

def least_segments(m):
    top = 4*m-1
    long = m-3
    pool = [(x,y,z) for y in range(1+top//long)
            for z in range(1+top//long-y)
            for x in range(1+top-long*(y+z))]
    def key(p):
        x,y,z = p
        return (x+long*(y+z),-x,-y,-z)
    return sorted(pool,key=key)[:4*m]

def shadow(m, seg, q):
    return len({tuple(a+b for a,b in zip(s,t)) for s in seg[:q] for t in seg[:m]})-q

exception = []
tested = 0
for m in range(5,12):
    s=least_segments(m)
    for q in range(1,4*m+1):
        g=shadow(m,s,q)
        excess=2*m*(q-1)-g*(g-m)
        assert excess<=m-1
        if excess>0 and q>=m-2:
            exception.append((m,q,g,excess))
        if q<=m-2:
            assert g==m+2*q-3
        tested+=1
assert exception==[(5,5,9,4)]
print(f"{tested} independent finite sumsets verified; exceptional tuple {exception[0]}")

count = 0
for m in range(5, 66):
    def weak(g):
        return 1+(g*(g-m)+m-1)//(2*m)
    def strong(g):
        return 1+g*(g-m)//(2*m)
    for x in range(m-1, 6*m+1):
        nx = weak(x)
        if x>=2*m-2:
            nx = max(strong(x),5 if (m,x)==(5,9) else 0)
        for y in range(m-1,6*m+1):
            i = min(weak(y),nx-3)
            if y<m+1:
                i=min(i,1) # The two-point shadow is m+1, monotone in q.
            if i<1 or y<5:
                continue
            n = min(nx,i+y-2)
            assert i+3<=n
            assert (x+y-m)**2>=4*m*(n+i-2)
            count+=1
print(f"{count} maximal positive-interior transfers passed for m=5..65 and x,y<=6m")
