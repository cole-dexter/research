"""Exact finite examples for ordered-restriction-minors.md. Run with python3 -I."""
from itertools import product
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from common_ray_triangles import add, hull, sites, triangle_count
from filled_homothetic_hulls import interior


def require(condition):
    if not condition:
        raise ValueError("ordered-minor check failed")


def rank(matrix, prime):
    rows = [[value % prime for value in row] for row in matrix]
    pivots = 0
    for col in range(len(rows[0])):
        pick = next((j for j in range(pivots, len(rows)) if rows[j][col]), None)
        if pick is None:
            continue
        rows[pivots], rows[pick] = rows[pick], rows[pivots]
        pivot = rows[pivots]
        inv = pow(pivot[col], -1, prime)
        for j in range(pivots+1, len(rows)):
            factor = rows[j][col] * inv
            rows[j] = [(a-factor*b) % prime for a, b in zip(rows[j], pivot)]
        pivots += 1
    return pivots


def verify_family(k):
    # A triangle plus a square has a different edge fan from the triangle.
    q = hull([(0,0), (6*k+3,1), (2,6*k+3)])
    shifts = list(product(range(k+1), repeat=2))
    p = hull(add(q, shifts))
    a_all, b_all = sites(p), sites(q)
    holes = [(1+2*x,1+2*y) for x,y in shifts]
    require(all(interior(z, q) for z in holes))
    b = b_all-{(2*k+2, 2)}
    a = a_all-set(holes)
    require(len(b) < len(b_all) and len(p) > len(q))
    require(all((1+x,1+y) in b for x,y in shifts))
    monomial_rank = max(sum((x+u,y+v) not in a for x,y in shifts) for u,v in b)
    require(monomial_rank <= (k//2+1)**2)

    prime = 1009
    def entry(z, s, base):
        x, y = z[0]-s[0], z[1]-s[1]
        if (x,y) not in b:
            return 0
        return pow(base, (x+(k+1)*y)**2, prime)

    # A nonzero determinant over this prime field certifies that the generic
    # integer-coefficient determinant is nonzero over characteristic zero.
    ranks = [rank([[entry(z,s,base) for s in shifts] for z in holes], prime)
             for base in (2,3,5,7)]
    require(max(ranks) == len(shifts))
    c = add(a,b)
    left, right = triangle_count(a,p), triangle_count(b,q)
    mixed = triangle_count(c,hull(add(p,q)))-left-right
    require(mixed > 0 and mixed*mixed > 4*left*right)
    print(f"K={k}: ordered rank {max(ranks)}, best single coefficient {monomial_rank}")


def verify_redundancy(k):
    q = hull([(0,0),(-4*k,4),(4*k,4)])
    p = hull([(-10*k,0),(10*k,0),(10*k,10),(-10*k,10)])
    b = sites(q)-{(0,3)}
    a = sites(p)-{(r,1) for r in range(1,k+1)}
    inner_a, inner_b = {z for z in a if interior(z,p)}, {z for z in b if interior(z,q)}
    first = add(inner_a,b)
    for r in range(1,k+1):
        z = (r,1)
        require(z not in first)
        require(all((r-s,0) in a and (s,1) in inner_b for s in range(1-k,k)))
        other_terms = {(r+x,1+y) for x,y in b if (x,y) != (0,0)}
        require(other_terms <= inner_a and other_terms <= first)
    print(f"K={k}: {k} redundant exponents, at least {2*k-1} representations each")


if __name__ == "__main__":
    for k in (2,3,4):
        verify_family(k)
        verify_redundancy(k)
