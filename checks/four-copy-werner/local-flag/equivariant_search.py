"""Independent SU(2) seeds and 3-copy physical compression for the flag search."""

import itertools
import time

import numpy as np
import scipy.linalg as la
from flag_search import optimal_other, physical, random_complex


def spin_data():
    """Irrep multiplicity bases for three copies of singlet plus spin one-half."""
    local = np.zeros((3, 3))
    local[1, 2] = 1
    raise_ = sum(
        np.kron(np.kron(np.eye(3**k), local), np.eye(3 ** (2 - k))) for k in range(3)
    )
    weight = np.array(
        [sum((0, 1, -1)[i] for i in w) for w in itertools.product(range(3), repeat=3)]
    )

    def highest(w):
        Z = np.eye(27)[:, weight == w]
        return Z @ la.null_space(raise_ @ Z)

    return highest(0), highest(1), raise_.T


S, D, lower = spin_data()


def frame(rng):
    v0 = S @ random_complex(rng, S.shape[1])
    v0 /= la.norm(v0)
    v1 = D @ random_complex(rng, D.shape[1])
    v1 /= la.norm(v1)
    v2 = lower @ v1
    V = np.array([v0, v1, v2])
    assert la.norm(V @ V.conj().T - np.eye(3)) < 1e-13
    return V


def apply_swap_metric(z):
    """Apply the product of the three operators I − F/2 in physical coordinates."""
    z = z.reshape((3,) * 6)
    for k in range(3):
        z = z - 0.5 * z.swapaxes(k, k + 3)
    return z.ravel()


def compression(u, v):
    vec = np.array([np.kron(x, y) for x in u for y in v])
    return vec.conj() @ np.array([apply_swap_metric(f) for f in vec]).T


def main():
    rng = np.random.default_rng(407149)
    start = time.monotonic()
    print("singlet and highest-spin-half multiplicities", S.shape[1], D.shape[1])
    umax, omin, worst = 0, 2, 0
    for k in range(512):
        u, v = frame(rng), frame(rng)
        K = compression(u, v)
        g, b = K[0, 0].real, K[5, 5].real
        z = (K[1, 3] + K[2, 6]) / 2
        e = 0.5 * g + 3 * b - 2 * z.real
        score, _ = physical(u, v)
        worst = max(worst, abs(e / 5 - score))
        ratio = (2 / 3) * abs(z) ** 2 / (g * b)
        umax = max(umax, ratio)
        if k < 36:
            bestv = 2
            for i in range(50):
                u, v, lam = optimal_other(u)
                v, u, lam = optimal_other(v)
                if bestv - lam < 2e-13:
                    break
                bestv = lam
            score, nrm = physical(u, v)
            omin = min(omin, score)
            assert abs(score - lam) < 3e-12 and abs(nrm - 1) < 1e-12
    print(
        "512 independent equivariant plane pairs; maximum physical phase-and-scaling ratio:",
        umax,
    )
    print(
        "explicit logical target ratio:",
        (2 / 3) * (13 / 4) ** 2 / (20 / 3),
        "ratio threshold 1",
    )
    print("worst equivariant compression vs physical C error", worst)
    print(
        "36 full unconstrained flag alternations from equivariant seeds; best normalized direct:",
        omin,
    )
    print("wall", time.monotonic() - start)
    assert worst < 3e-12


if __name__ == "__main__":
    main()
