"""Exact arithmetic for flag-activation.md. Run with python3 activation.py."""

from fractions import Fraction as F
from itertools import combinations_with_replacement, product


def basis(i, j):
    return [int(k == 3*i + j) for k in range(9)]


def add_vectors(x, y, sign=1):
    return [a + sign*b for a, b in zip(x, y)]


def outer(x, y):
    return [[a*b for b in y] for a in x]


def diagonal(entries):
    return [[entries[i] if i == j else 0 for j in range(9)] for i in range(9)]


def combine(*terms):
    return [[sum(c*M[i][j] for c, M in terms) for j in range(9)] for i in range(9)]


def partial_transpose(M):
    return [[M[3*(i//3) + j%3][3*(j//3) + i%3] for j in range(9)] for i in range(9)]


def apply(M, x):
    return [sum(a*b for a, b in zip(row, x)) for row in M]


def inner(x, y):
    return sum(a*b for a, b in zip(x, y))


def trace_product(M, N):
    return sum(M[i][j]*N[j][i] for i, j in product(range(9), repeat=2))


def state(g, beta, r, theta, L, shift):
    return combine((g, p0), (beta, both), (r, outer(z,z)),
                   (theta, outer(v,z)), (theta, outer(z,v)),
                   (L, mixed), (shift, identity))


def check_squares(g, beta, r, theta, L):
    # Both sides are homogeneous quadratics. Values on e_i + e_j
    # (including 2e_i) determine all six coefficients by polarization.
    A = beta + r
    c = (g-theta**2/A, 2*beta-beta**2/A, 2*L-2*theta*beta/A)
    assert A > 0 and min(c) > 0
    for i, j in combinations_with_replacement(range(3), 2):
        a, t, b = [int(k == i) + int(k == j) for k in range(3)]
        lower = g*a*a + beta*((t-b)**2+b*b) + r*t*t - 2*theta*a*t + 2*L*a*b
        sos = A*(t-(theta*a+beta*b)/A)**2 + c[0]*a*a + c[1]*b*b + c[2]*a*b
        assert lower == sos
    return c


v = basis(0, 0)
z = add_vectors(basis(1, 1), basis(2, 2))
omega = add_vectors(v, z)
identity = diagonal([1]*9)
p0 = outer(v, v)
both = diagonal([int(i > 0 and j > 0) for i, j in product(range(3), repeat=2)])
mixed = combine((1, identity), (-1, p0), (-1, both))
T = combine((1, p0), (1, both), (-F(1, 2), outer(omega, omega)))

# Each of the five sectors is supplied with a rational orthogonal basis.
sectors = [[v],
           [add_vectors(basis(0,i), basis(i,0)) for i in (1,2)],
           [basis(1,1), basis(2,2), add_vectors(basis(1,2), basis(2,1))],
           [add_vectors(basis(0,i), basis(i,0), -1) for i in (1,2)],
           [add_vectors(basis(1,2), basis(2,1), -1)]]
all_vectors = sum(sectors, [])
assert len(all_vectors) == 9
assert all(inner(x,y) == 0 for i,x in enumerate(all_vectors) for y in all_vectors[i+1:])


def check(name, params, shift, metric, upper, activation):
    g, beta, r, theta, L = map(F, params)
    S = state(g, beta, r, theta, L, shift)
    R = partial_transpose(S)
    assert partial_transpose(R) == S
    eigen = [x+shift for x in (g, L+theta, beta+r, L-theta, beta-r)]
    for vectors, val in zip(sectors, eigen):
        assert all(apply(R,x) == [val*y for y in x] for x in vectors)
    assert min(eigen) > 0
    # Negative determinant of the form on the orthogonal pair v,z.
    assert inner(v,apply(S,v))*inner(z,apply(S,z)) < inner(v,apply(S,z))**2
    x, y = map(F, metric)
    weights = [x*x, x*y, y*y, x*y, y*y]
    assert all(w/8 <= a <= upper*w for w,a in zip(weights,eigen))
    tr = trace_product(R,identity)
    signed = trace_product(S,T)
    assert signed == g/2 + 3*beta - 2*theta + F(7,2)*shift
    assert signed/(tr*5*F(15,2)) == activation
    print(name, "SOS", check_squares(g,beta,r,theta,L), "raw", signed,
          "trace", tr, "normalized activation", activation)
    return eigen, tr


first, tr = check("first", [8,1,1,F(15,4),4], F(1,8),
                  [F(5,2),1], F(27,8), -F(1,18675))
second, _ = check("second", [F(20,3),1,F(2,3),F(13,4),5], 0,
                  [6,F(3,2)], 1, -F(1,7200))

# Lipschitz distance to single physical filters in operator norm.
assert (first[2]-8*first[4])/(9*tr) == F(1,249)
assert second[2] <= 8*second[4]
# Eigenvalues of the separable metric from the common-unitary twirl.
metric_twirl = [F(k,2) for k in (19,19,7,1,1)]
assert all(x <= y <= 8*x for x,y in zip(first,metric_twirl))
print("singlet distance, product metrics, and convexified metric verified")
