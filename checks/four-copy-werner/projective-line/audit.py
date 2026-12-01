"""Exact independent replay, using only Python and NumPy. No spectral routines."""

from fractions import Fraction as F
from pathlib import Path
import random
import numpy as np

rng = random.Random(20261201)
values = (-3, -2, -1, 1, 2, 3)
u = np.array([rng.choice(values) for i in range(27)], dtype=np.int64)
B = np.array([rng.choice(values) for i in range(162)], dtype=np.int64).reshape(81, 2)
A = np.zeros_like(B)
A[:27, 0] = A[27:54, 1] = u


def det3(M):
    a, b, c = (list(map(int, row)) for row in M)
    return (
        a[0] * (b[1] * c[2] - b[2] * c[1])
        - a[1] * (b[0] * c[2] - b[2] * c[0])
        + a[2] * (b[0] * c[1] - b[1] * c[0])
    )


def unfold_minors(data, sites):
    minors = []
    for j in range(sites):
        U = np.moveaxis(data, j, 0).reshape(3, -1)
        minors.append(det3(U @ U.T))
    assert min(minors) > 0
    return minors


def physical(A):
    """Columns of (A ⊗ I)^T (2I−|Ω><Ω|)^⊗4 (A ⊗ I) by action on basis kets."""
    result = np.zeros((162, 162), dtype=np.int64)
    for j, b in np.ndindex(2, 81):
        ket = np.zeros((81, 81), dtype=np.int64)
        ket[:, b] = A[:, j]
        Y = ket.reshape((3,) * 8)
        for i in range(4):
            M = np.moveaxis(Y, (i, i + 4), (0, 1))
            dsum = np.sum(M.diagonal(axis1=0, axis2=1), axis=-1)
            M *= 2
            for a in range(3):
                M[a, a] -= dsum
        result[:, 81 * j + b] = (A.T @ Y.reshape(81, 81)).ravel()
    return result


def new_basis(M):
    # Columns are unnormalized independent logical/Bob basis vectors.
    s = np.zeros_like(M)
    perm = [(0, 1), (0, 2), (1, 0), (1, 2)]
    for i in range(27):
        s[i, i] = 1
        s[108 + i, i] = 1
        s[i, 27 + i] = 1
        s[108 + i, 27 + i] = -1
        for j, (logical, bob) in enumerate(perm):
            s[81 * logical + 27 * bob + i, 54 + 27 * j + i] = 1
    return s.T @ M @ s


print("anchor one-site tail Gram determinants:", unfold_minors(u.reshape(3, 3, 3), 3))
print(
    "direction one-site Gram determinants:", unfold_minors(B.reshape(3, 3, 3, 3, 2), 4)
)
assert np.array_equal(A.T @ A, [[131, 0], [0, 131]])
assert np.array_equal(B.T @ B, [[363, 20], [20, 343]])
for shift in np.ndindex(3, 3, 3, 3):
    if any(shift):
        T = abs(B[:, 0]).reshape(3, 3, 3, 3)
        assert not np.array_equal(T, np.roll(T, shift, axis=(0, 1, 2, 3)))
# B has no zero amplitudes. A nontrivial pure Z Pauli cannot stabilize it
# either, since its computational-basis phase is nonconstant.

C0 = new_basis(physical(A))
C2 = new_basis(physical(B))
C1 = new_basis(physical(A + B)) - C0 - C2
assert np.array_equal(new_basis(physical(A - B)), C0 - C1 + C2)
assert not C0[:27, :].any() and not C1[:27, :27].any()


def matrix_at(r, sign):
    """Sixteen times the kernel-rescaled matrix at s=r/4."""
    out = np.zeros_like(C0)
    out[:27, :27] = 16 * C2[:27, :27]
    out[:27, 27:] = 4 * ((4 - r) * sign * C1[:27, 27:] + r * C2[:27, 27:])
    out[27:, :27] = out[:27, 27:].T
    out[27:, 27:] = ((4 - r) ** 2 * C0 + r * (4 - r) * sign * C1 + r * r * C2)[27:, 27:]
    return out


margin = None
with np.load(Path(__file__).with_name("factors.npz"), allow_pickle=False) as certs:
    for sign in (1, -1):
        for left in (0, 1):
            end0, mid, end1 = [
                matrix_at(i, sign) for i in (2 * left, 2 * left + 1, 2 * left + 2)
            ]
            assert (
                not (end0 % 2).any()
                and not (end1 % 2).any()
                and not ((end0 + end1) % 4).any()
            )
            for j, M in enumerate((end0 // 2, mid - (end0 + end1) // 4, end1 // 2)):
                # Every M is eight times the respective Bernstein control.
                key = f"s{sign}_l{left}_d1_i{j}"
                Z = certs[key]
                scale = int(certs[key + "_scale"])
                assert scale > 0 and Z.shape == (162, 162) and Z.dtype == np.int64
                assert M.dtype == np.int64 and np.array_equal(M, M.T)
                # Check integer magnitude bounds before matrix multiplication.
                maxZ = max(abs(int(Z.max())), abs(int(Z.min())))
                maxM = max(abs(int(M.max())), abs(int(M.min())))
                assert 162 * maxZ**2 + scale**2 * maxM < 2**62
                R = scale**2 * M - Z @ Z.T
                assert 162 * int(np.max(abs(R))) < 2**62
                m = int(np.min(2 * np.diag(R) - np.sum(abs(R), axis=1)))
                assert m > 0
                value = F(m, 8 * scale**2)
                margin = value if margin is None else min(margin, value)

assert margin == F(130425, 2048)
perturb = F(1, 50)
err = 2816 * perturb + 32 * perturb**2
assert err < margin
print("12 strict control matrices; uniform kernel-rescaled margin:", margin)
print("uniform operator-norm perturbation radius:", perturb, "with loss at most", err)
