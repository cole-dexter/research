"""Independently test the Hessian blocks in the original four-site tensor basis.

Arithmetic is over Z[omega] with Python integers. No floating point is used.
"""
from functools import reduce
from itertools import product
from math import gcd
import numpy as np
import certify as cert

N = 81
RES = np.array(list(product(cert.TRITS, repeat=3)))
RES_INDEX = np.array([9, 3, 1])


def zeros(*shape):
    return np.zeros((*shape, 2), dtype=object)


def conjugate(a):
    return np.stack((a[..., 0] - a[..., 1], -a[..., 1]), axis=-1)


def multiply(a, b):
    ua, va = a[..., 0], a[..., 1]
    ub, vb = b[..., 0], b[..., 1]
    return np.stack((ua * ub - va * vb, ua * vb + va * ub - va * vb), axis=-1)


def matmul(a, b):
    ua, va = a[..., 0], a[..., 1]
    ub, vb = b[..., 0], b[..., 1]
    vv = va @ vb
    return np.stack((ua @ ub - vv, ua @ vb + va @ ub - vv), axis=-1)


def adjoint(a):
    return conjugate(a).transpose(1, 0, 2)


def twice_real(e):
    return int(2 * e[0] - e[1])


def inner(a, b):
    return multiply(conjugate(a), b).sum(axis=(0, 1))


def residual_weyl(w, ket):
    targets = ((RES + w[:3]) % 3) @ RES_INDEX
    phase = np.array(cert.ROOT, dtype=object)[RES @ w[3:] % 3]
    out = zeros(27)
    out[targets] = multiply(phase, ket)
    return out


def physical_frame(g):
    # Simultaneous +1 eigenvector by applying the unnormalized projectors.
    for seed in range(27):
        ket = zeros(27)
        ket[seed, 0] = 1
        for row in g:
            once = residual_weyl(row, ket)
            ket = ket + once + residual_weyl(row, once)
        if np.any(ket):
            break
    assert np.any(ket)
    ket //= reduce(gcd, ket.flatten())
    shifts = cert.shift_generators(g)
    residual = zeros(27, 27)
    for col, powers in enumerate(RES):
        current = ket.copy()
        for row, exponent in zip(shifts, powers):
            for _ in range(exponent):
                current = residual_weyl(row, current)
        residual[:, col] = current
    B = zeros(N, N)
    for old_t in range(3):
        physical = (old_t + np.column_stack((RES, -RES.sum(axis=1)))) % 3 @ cert.INDEX
        for new_t in range(3):
            phase = np.array(cert.ROOT[-old_t * new_t % 3], dtype=object)
            B[physical, new_t * 27:(new_t + 1) * 27] = multiply(phase, residual)
    gram = matmul(adjoint(B), B)
    norm = gram[0, 0, 0]
    assert norm > 0
    assert np.array_equal(gram[..., 0], norm * np.eye(N, dtype=int))
    assert not np.any(gram[..., 1])
    return B, norm


def physical_16H(a):
    """Apply the product of four maps A->2A-I_i tensor Tr_i(A)."""
    tensor = a.reshape((3,) * 8 + (2,))
    for site in range(4):
        view = np.moveaxis(tensor, (site, site + 4), (0, 1))
        partial = sum(view[t, t] for t in range(3))
        view = 2 * view
        for t in range(3):
            view[t, t] -= partial
        tensor = np.moveaxis(view, (0, 1), (site, site + 4))
    return tensor.reshape(N, N, 2)


def check(g, key, idx):
    chart = cert.chart_data(key, idx, cert.fourier_kernel(g))
    d, pivots, Z, den, _ = chart
    B, norm = physical_frame(g)
    Bstar = adjoint(B)

    def physical(a):
        return matmul(matmul(B, a), Bstar)

    C, E, A = zeros(N, N), zeros(N, N), zeros(N, N)
    for j, c in pivots.items():
        C[cert.SUM[j, d], j] = c
    HC = physical_16H(physical(C))
    decoded_HC = 81 * matmul(matmul(Bstar, HC), B)
    expected = zeros(N, N)
    for i, value in Z.items():
        expected[cert.SUM[i, d], i] = np.array(value, dtype=object) * norm ** 2
    assert np.array_equal(decoded_HC, expected)
    assert np.all(inner(physical(C), HC) == 0)

    # Generic complex tangent in the new basis, chosen without using any Fourier entries.
    rng = np.random.default_rng(6741)
    for r in range(N):
        for col in range(N):
            if cert.DIFF[r, d] in pivots or col in pivots:
                E[r, col] = rng.integers(-2, 3, size=2).tolist()
    # den times the order-two Schur-completion coefficient, including offdiagonal cells.
    for j, cj in pivots.items():
        left, right = E[:, j].copy(), E[cert.SUM[j, d], :].copy()
        for k in pivots:
            left[cert.SUM[k, d]] = (0, 0)
            right[k] = (0, 0)
        A += multiply(multiply(left[:, None], right[None]), np.array(cert.conj(cj), dtype=object))

    curvature = twice_real(inner(HC, physical(A)))
    physical_E = physical(E)
    diagonal = inner(physical_E, physical_16H(physical_E))
    assert diagonal[1] == 0
    full = 81 * (den * diagonal[0] + curvature)
    sector = 0
    for v, plus, minus, block in cert.chart_blocks(*chart):
        entries = [E[cert.SUM[i, cert.SUM[d, v]], i] for i in plus]
        entries += [conjugate(E[cert.SUM[i, cert.DIFF[d, v]], i]) for i in minus]
        vector = np.array(entries, dtype=object)[:, None, :]
        val = matmul(matmul(adjoint(vector), np.array(block, dtype=object)), vector)[0, 0]
        assert val[1] == 0
        sector += val[0]
    assert full == norm ** 2 * sector and curvature != 0
    print(f'Offset {key[0]}, weights {key[2]}: exact gradient and physical Hessian agree.')


def main():
    cases = {}
    for g in cert.lagrangians():
        for key, idx in cert.zero_profiles(g):
            kind = (key[0], max(key[2]))
            # Prefer a frame with both shift and phase entries to exercise signs.
            score = int(np.count_nonzero(g[:, :3]) * np.count_nonzero(g[:, 3:]))
            if kind not in cases or score > cases[kind][0]:
                cases[kind] = (score, g, key, idx)
    assert len(cases) == 3
    for _, g, key, idx in cases.values():
        check(g, key, idx)


if __name__ == '__main__':
    main()
