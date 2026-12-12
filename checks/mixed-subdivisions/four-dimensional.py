"""Exact auxiliary arithmetic for the four-dimensional examples.

This checks the six-site obstruction and conditional polynomial comparisons.
The geometric realization of simultaneous bounds is a separate question.
"""
from fractions import Fraction as F
from itertools import combinations
from math import comb

def det(M):
    if not M:
        return 1
    return sum((-1)**k * a * det([r[:k]+r[k+1:] for r in M[1:]])
               for k, a in enumerate(M[0]) if a)

# 0, e1, e3, e2+e3, e4, e1+e2+e4
A = [(0,0,0,0),(1,0,0,0),(0,0,1,0),(0,1,1,0),(0,0,0,1),(1,1,0,1)]
points = range(len(A))
def orient(I):
    return det([A[i]+(1,) for i in I])

assert abs(orient(range(5))) == 1   # Q is a lattice 4-simplex inside P.
assert all(abs(orient(I)) == 1 for I in combinations(points,5))
assert all(sum(A[i][j] for i in (1,3,4)) == sum(A[i][j] for i in (0,2,5))
           for j in range(4))
facets = []
for face in combinations(points,4):
    signs = [orient(face+(i,)) for i in points if i not in face]
    if signs[0]*signs[1] > 0:
        facets.append(face)
# Cone all facets not incident to the origin over the origin.
vol24 = sum(abs(orient((0,)+f)) for f in facets if 0 not in f)
assert len(facets) == 9 and vol24 == 3
# P + tQ is inside (1+t)P with equality at t=0. Compare derivatives.
upper = (4*vol24)//4
required = (4*len(facets)+4)//5
assert (upper,required)==(3,8)
print("Boundary tetrahedra",len(facets),"normalized 4-volume",vol24)
print("Upper bound on the number of (3,1) cells:", upper,
      "while four fifths of the boundary count requires at least",required)
# Test whether the candidate bound 21T/5 + 11 would suffice for small m.
for m in (1,2):
    T = 3*m*m
    lb = F(21,5)*T+11
    u0 = {1:F(13,10),2:F(18,10)}[m]
    assert u0**4 < T and (u0+1)**4 > lb
    print("Strictly insufficient comparison at m =",m,"with left side",lb)
# Certify the coefficients of the two positive lower bounds for the
# surplus over (1+u)^4. For the three segments 22m >= 38u^2/3
# since u^4 = 3m^2. For the prism 28m = 14u^2 exactly.
assert 22**2 > F(38,3)**2 * 3
for c,linear in ((3,F(38,3)),(4,F(14))):
    coeff = [0,-4,linear-6,-4,F(4,c)]
    shift = [sum(coeff[i] * comb(i,k) for i in range(k,5)) for k in range(5)]
    if c==3:
        # u>1, positive coefficients after shifting u=1+v, v>0.
        assert min(shift)>=0 and shift[-1]>0
    else:
        # u^2 (u-2)^2 + 4u(u-1)
        assert coeff==[0,-4,8,-4,1]
    print("Conditional fourth-power comparison passed for c =",c,"and all m >= 1.")
