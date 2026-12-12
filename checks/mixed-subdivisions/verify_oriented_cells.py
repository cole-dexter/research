"""Exact regression tests for Paper III's graph and polygon constructions.

No solver is used. The polygon examples and their lifts are integral, and
all predicates use integers or fractions. Run from any directory with
Python 3.10 or later, with two-paths.py in this directory.
"""
from fractions import Fraction
from itertools import combinations, permutations, product
from pathlib import Path
from runpy import run_path

check = run_path(str(Path(__file__).with_name("two-paths.py")))
check_intersection, cross = check["check_intersection"], check["cross"]
difference, dot = check["difference"], check["dot"]


def signed(P, indices):
    a, b, c, d = (P[i] for i in indices)
    return dot(difference(b, a), cross(difference(c, a), difference(d, a)))


def strict(P, T, heights):
    """All vertical slacks are strictly positive, by Cramer's rule."""
    D = signed(P, T)
    assert D
    for j in range(len(P)):
        if j in T:
            continue
        num = sum(heights[i]*signed(P, T[:k]+(j,)+T[k+1:]) for k, i in enumerate(T))
        if D * (D*heights[j]-num) <= 0:
            return False
    return True


def verify_cells(P, tets, norm_volume):
    assert set().union(*tets) == set(range(len(P)))
    cells = [abs(signed(P, T)) for T in tets]
    assert min(cells) > 0 and sum(cells) == norm_volume
    for S, T in combinations(tets, 2):
        check_intersection(S, T, P)


def acyclic(arrows):
    """Delete sources, disregarding duplicate incidences of an arrow."""
    arcs = set(arrows)
    while arcs:
        heads = {j for i, j in arcs}
        smaller = {(i, j) for i, j in arcs if i in heads}
        if len(smaller) == len(arcs):
            return False
        arcs = smaller
    return True


def triangulated_square():
    """Two triangles, five edges, six incidences and every orientation."""
    vertices = [(0, 0), (3, 0), (3, 3), (0, 3)]
    P = [(x, y, z) for z in (0, 1) for x, y in vertices]+[(2, 1, 1), (1, 2, 1)]
    faces = [(0, 1, 2), (0, 2, 3)]
    edges = sorted({pair for F in faces for pair in combinations(F, 2)})
    f = (0, 3000, 0, 3000)
    samples = list(permutations(range(4)))
    tested = 0
    for signs in product((0, 1), repeat=5):
        orient = {e: e if s else e[::-1] for e, s in zip(edges, signs)}
        tets, marked, arcs = [], [], []
        for center, F in enumerate(faces, 8):
            tets.append(F+(center,))
            for e in combinations(F, 2):
                i, j = orient[e]
                target = (i, j, i+4, center)
                tets.extend([target, (j, i+4, j+4, center)])
                marked.append(target)
                arcs.append((i, j))
        verify_cells(P, tets, 54)
        covered = []
        for rank in samples:
            h = tuple(f[i]+rank[i] for i in range(4))+f+(900, 900)
            good = {k for k, T in enumerate(marked) if strict(P, T, h)}
            assert good == {k for k, (i, j) in enumerate(arcs) if rank[i] > rank[j]}
            covered.append(good)
        for mask in range(1 << 6):
            selected = {j for j in range(6) if (mask >> j) & 1}
            expected = acyclic(arcs[j] for j in selected)
            assert any(selected <= good for good in covered) == expected
            tested += 1
    print(tested, "subfamilies on a square, including repeated internal arrows")


def det(p, q):
    return p[0]*q[1]-p[1]*q[0]


def polygon(U):
    """A small clockwise turn, plus a generic shift of the center."""
    m = len(U)
    idx = range(m)
    A = [(100000*x, 100000*y) for x, y in U]
    B = [(100000*x+y, 100000*y-x) for x, y in U]
    C = (11, 37)
    P = [(x, y, 0) for x, y in A]+[(x, y, 1) for x, y in B+[C]]
    for V in (A, B+[C]):
        assert all(det(difference(q, p), difference(r, p))
                   for p, q, r in combinations(V, 3))
    for p, q in combinations(A, 2):
        assert all(det(difference(q, p), difference(s, r))
                   for r, s in combinations(B+[C], 2))
    alpha, beta, targets = [], [], []
    tets = [(0, i, i+1, 2*m) for i in range(1, m-1)]
    lateral = set()
    for i in idx:
        j = (i+1) % m
        d, e = difference(A[j], A[i]), difference(B[j], B[i])
        assert all(det(d, difference(a, A[i])) > 0 for a in A if a not in (A[i], A[j]))
        assert all(det(e, difference(b, B[i])) > 0 for b in B+[C] if b not in (B[i], B[j]))
        w = difference(B[i], C)
        alpha.append(Fraction(det(e, w), det(d, w)))
        beta.append(Fraction(det(d, e), det(d, w)))
        dual = [(i, j, m+j), (i, m+i, m+j)]
        lateral.update(frozenset(f) for f in dual)
        T = (i, j, m+i, 2*m)
        targets.append(T)
        tets.extend([T, (j, m+i, m+j, 2*m), (i, j, m+i, m+j)])
    assert min(alpha) > 0 and min(beta) > 0
    margins = [(1+beta[i])/alpha[i]-1/alpha[i-1] for i in idx]
    assert min(margins) > 0

    # Enumerate all hull facets and cone them to the top center.
    hull = set()
    for I in combinations(range(len(P)), 3):
        signs = [signed(P, I+(j,)) for j in range(len(P))]
        if min(signs) >= 0 or max(signs) <= 0:
            hull.add(frozenset(j for j, s in enumerate(signs) if s == 0))
    assert hull == lateral | {frozenset(idx), frozenset(range(m, 2*m+1))}
    vol = sum(abs(signed(P, (0, i, i+1, 2*m))) for i in range(1, m-1))
    vol += sum(abs(signed(P, tuple(tri)+(2*m,))) for tri in lateral)
    verify_cells(P, tets, vol)
    for omit in idx:
        h = [(omit-i) % m for i in idx]+[0]*m+[-1000]
        assert {i for i in idx if not strict(P, targets[i], h)} == {omit}
    print(m, "rotated polygon targets, all proper subfamilies certified,",
          "positive cyclic coefficient margin", min(margins))


if __name__ == "__main__":
    triangulated_square()
    polygon([(10000, 0), (-5000, 8660), (-5000, -8660)])
    polygon([(10000, 0), (0, 10000), (-10000, 0), (0, -10000)])
    polygon([(10000, 0), (3090, 9511), (-8090, 5878), (-8090, -5878), (3090, -9511)])
    polygon([(10000, 0), (7071, 7071), (0, 10000), (-7071, 7071),
             (-10000, 0), (-7071, -7071), (0, -10000), (7071, -7071)])
