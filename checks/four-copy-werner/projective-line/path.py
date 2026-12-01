"""Four qutrits: a rank-two Alice support path and unrestricted complex Bob.

All cone certificates are checked by integer arithmetic. Floating point linear
algebra only constructs candidate lower-triangular factors for these checks.
"""

import random
import numpy as np


def plane(seed):
    r = random.Random(seed)
    u = np.array([r.choice([-3, -2, -1, 1, 2, 3]) for _ in range(27)], np.int64)
    A = np.kron(np.eye(3, dtype=np.int64)[:, :2], u[:, None])
    B = np.array(
        [[r.choice([-3, -2, -1, 1, 2, 3]) for _ in range(2)] for _ in range(81)],
        np.int64,
    )
    return A, B


def lift(X):
    # Sixteen times the Bob operator resulting from the Alice contraction.
    y = X.reshape((3,) * 8).copy()
    for j in range(4):
        m = np.moveaxis(y, (j, j + 4), (0, 1))
        tr = m[0, 0] + m[1, 1] + m[2, 2]
        m *= -1
        for i in range(3):
            m[i, i] += 2 * tr
    return y.reshape(81, 81)


def compression(A, B):
    return np.block(
        [[lift(np.outer(A[:, i], B[:, j])) for j in range(2)] for i in range(2)]
    )


def chosen_basis():
    # First 27 vectors are the kernel (|0,0>+|1,1>) tensor each tail.
    eye = np.eye(162, dtype=np.int64)
    e = eye.reshape(162, 2, 3, 27)
    return np.column_stack(
        [
            e[:, 0, 0] + e[:, 1, 1],
            e[:, 0, 0] - e[:, 1, 1],
            e[:, 0, 1],
            e[:, 0, 2],
            e[:, 1, 0],
            e[:, 1, 2],
        ]
    )


def polynomial(A, B):
    S = chosen_basis()
    convert = lambda K: S.T @ K @ S
    C0 = convert(compression(A, A))
    AB = compression(A, B)
    C1 = convert(AB + AB.T)
    C2 = convert(compression(B, B))
    assert not C0[:27].any() and not C1[:27, :27].any()
    # Bernstein controls for diag(I/s,I) C((1-s)A+sign*sB) diag(I/s,I).
    # Store twice each control matrix, requiring no fractions.
    for sign in [1, -1]:
        controls = []
        for idx in range(3):
            T = np.zeros_like(C0)
            T[:27, :27] = 2 * C2[:27, :27]
            T[:27, 27:] = (2 - idx) * sign * C1[:27, 27:] + idx * C2[:27, 27:]
            T[27:, :27] = T[:27, 27:].T
            T[27:, 27:] = [2 * C0, sign * C1, 2 * C2][idx][27:, 27:]
            assert np.array_equal(T, T.T)
            controls.append(T)
        yield sign, controls


def integer_certificate(M, save=None):
    n = len(M)
    if not np.array_equal(M, M.T):
        raise ValueError("matrix is not symmetric")
    delta = np.linalg.eigvalsh(M)[0] / 2
    if delta <= 0:
        return False
    L = np.linalg.cholesky(M - delta * np.eye(n))
    # Scale enough for diagonal dominance, subject to a rigorous int64 bound.
    for scale in (64, 256, 1024, 4096, 16384, 65536, 262144):
        Z = np.rint(L * scale).astype(np.int64)
        # Bounds also cover summation of each absolute residual row.
        zmax = int(np.max(abs(Z)))
        mmax = int(np.max(abs(M)))
        bound = n * zmax * zmax + scale**2 * mmax
        if bound >= 2**62:
            continue
        R = scale**2 * M - Z @ Z.T
        if int(np.max(abs(R))) * n >= 2**62:
            continue
        d = np.diag(R)
        margin = int(np.min(2 * d - np.sum(abs(R), axis=1)))
        if margin > 0:
            if save is not None:
                save.append(Z)
            return (margin, scale)
    return False


def verify(seed, verbose=True, store=False):
    A, B = plane(seed)
    stats = []
    arrays = {}
    for sign, controls in polynomial(A, B):

        def cert(cs, left, depth):
            factors = []
            verdict = [integer_certificate(c, factors) for c in cs]
            if all(verdict):
                stats.append((sign, left, depth, verdict))
                if store:
                    for idx, (Z, (_, scale)) in enumerate(zip(factors, verdict)):
                        key = f"s{sign}_l{left}_d{depth}_i{idx}"
                        arrays[key] = Z
                        arrays[key + "_scale"] = np.array(scale, dtype=np.int64)
                return
            if depth >= 11:
                raise ArithmeticError((seed, sign, left, depth))
            U, V, W = cs
            # The same positive factor 4 was used on all child controls.
            assert max(int(np.max(abs(m))) for m in cs) * 4 < 2**62
            middle = U + 2 * V + W
            cert((4 * U, 2 * (U + V), middle), 2 * left, depth + 1)
            cert((middle, 2 * (V + W), 4 * W), 2 * left + 1, depth + 1)

        cert(controls, 0, 0)
    if verbose:
        print(
            "seed",
            seed,
            "pieces",
            len(stats),
            "max-depth",
            max(x[2] for x in stats),
            "minimum checked integer residual margin",
            min(m for _, _, _, vs in stats for m, _ in vs),
        )
    if store:
        from pathlib import Path

        np.savez_compressed(Path(__file__).with_name("factors.npz"), **arrays)
    return stats


if __name__ == "__main__":
    verify(20261201, store=True)
