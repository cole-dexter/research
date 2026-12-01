"""Check the conditional wedge Hessian against the physical Werner matrix.

The arrays store real and imaginary parts separately as arbitrary-precision
Python integers. All local operators are scaled by 2 per site to remain integral.
Run with Python 3 and NumPy.
"""
from itertools import product

import numpy as np


def gaussian_matrix(rng, shape):
    return tuple(rng.integers(-2, 3, size=shape).astype(object) for _ in range(2))


def add(x, y):
    return x[0] + y[0], x[1] + y[1]


def scaled(t, x):
    return t*x[0], t*x[1]


def multiply(x, y):
    return x[0]*y[0] - x[1]*y[1], x[1]*y[0] + x[0]*y[1]


def matmul(x, y):
    return x[0]@y[0] - x[1]@y[1], x[1]@y[0] + x[0]@y[1]


def adjoint(x):
    return x[0].T, -x[1].T


def tensor(x, y):
    return (np.kron(x[0], y[0]) - np.kron(x[1], y[1]),
            np.kron(x[0], y[1]) + np.kron(x[1], y[0]))


def inner(x, y):
    return (int(np.sum(x[0]*y[0] + x[1]*y[1])),
            int(np.sum(x[0]*y[1] - x[1]*y[0])))


def column(x, j):
    return x[0][:, j], x[1][:, j]


def join_columns(items):
    return tuple(np.stack([item[k] for item in items], axis=1) for k in range(2))


def apply_werner(matrix, n):
    """Apply 2^n times the physical operator to a vectorized matrix."""
    def apply_part(part):
        data = part.reshape((3,)*(2*n)).copy()
        for site in range(n):
            local = np.moveaxis(data, (site, site+n), (0, 1))
            trace = np.trace(local, axis1=0, axis2=1)
            data *= 2
            for j in range(3):
                local[j,j] -= trace
        return data.reshape(3**n, 3**n)

    return tuple(apply_part(part) for part in matrix)


def tail_inner(left, right, n):
    """Hilbert-column inner product with the spectator metric scaled by 2^n."""
    def apply_part(part):
        data = part.reshape((3,)*(2*n))
        for site in range(n):
            data = 2*data - data.swapaxes(site, n+site)
        return data.ravel()

    overlaps = [inner(column(left, j), tuple(apply_part(a) for a in column(right, j)))
                for j in range(left[0].shape[1])]
    return sum(x[0] for x in overlaps), sum(x[1] for x in overlaps)


def physical_frame(m, e, logical, tail):
    indices = [idx for idx, word in enumerate(product(range(3), repeat=m)) if 2 not in word]
    frame = tuple(np.zeros((3**m, 3**e, 2), dtype=object) for _ in range(2))
    for j in range(2):
        entries = tensor(column(logical, j), tail)
        for k in range(2):
            frame[k][indices,:,j] = entries[k].reshape(2**m,3**e)
    return tuple(a.reshape(3**(m+e), 2) for a in frame)


def outside_frame(m, e, directions):
    frame = tuple(np.zeros((3**m, 3**e, 2), dtype=object) for _ in range(2))
    for k in range(2):
        frame[k][-1] = directions[k]
    return tuple(a.reshape(3**(m+e), 2) for a in frame)


def check_case(rng, m, e):
    """Use unrelated complex spectator vectors even when they span three local levels."""
    u = gaussian_matrix(rng, (2**m, 2))
    g, h = [gaussian_matrix(rng, (3**e,)) for _ in range(2)]
    x, y = [gaussian_matrix(rng, (3**e, 2)) for _ in range(2)]
    j = np.array([[0,-1],[1,0]], dtype=object)
    spin = np.ones((1,1), dtype=object)
    for _ in range(m):
        spin = np.kron(spin,j)
    v = spin@u[0]@j, -spin@u[1]@j

    alice, bob = physical_frame(m,e,u,g), physical_frame(m,e,v,h)
    dx, dy = outside_frame(m,e,x), outside_frame(m,e,y)
    base = matmul(alice, adjoint(bob))
    tangent = add(matmul(dx, adjoint(bob)), matmul(alice, adjoint(dy)))
    curvature = matmul(dx, adjoint(dy))
    physical = (inner(tangent, apply_werner(tangent,m+e))[0]
                + 2*inner(curvature, apply_werner(base,m+e))[0])

    left = join_columns([tensor(column(x,j), h) for j in range(2)])
    right = join_columns([tensor(g, column(y,j)) for j in range(2)])
    lv, nu = matmul(left, adjoint(v)), matmul(right, adjoint(u))
    diagonal = tail_inner(lv,lv,e)[0] + tail_inner(nu,nu,e)[0]
    delta = inner(v,u)
    cross_term = multiply(delta, tail_inner(left,right,e))[0]
    predicted = 2**m*diagonal + 2*(-1)**m*cross_term
    assert predicted == physical

    if m == 1:
        assert delta[0] % 2 == delta[1] % 2 == 0
        gamma = delta[0]//2, delta[1]//2
        assert gamma != (0,0)
        difference = add(multiply((gamma[0],-gamma[1]), lv), scaled(-1, multiply(gamma,nu)))
        assert physical * (gamma[0]**2+gamma[1]**2) == 2**m * tail_inner(difference,difference,e)[0]
    else:
        assert physical >= (2**m-2)*diagonal
    print(f"mask size {m}, spectator sites {e}, scaled physical quadratic coefficient {physical}")


if __name__ == "__main__":
    random = np.random.default_rng(374297)
    for mask_size, spectator_sites in ((1,1),(1,2),(2,2),(3,1),(4,0)):
        check_case(random, mask_size, spectator_sites)
