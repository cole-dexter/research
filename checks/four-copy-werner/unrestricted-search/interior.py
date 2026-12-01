"""Follow thick local minima by a log-det barrier on all eight one-body marginals."""

from pathlib import Path
import json
import math
import numpy as np
from scipy.optimize import minimize
from search import apply, factors, pack, initial, exact, evaluate, encoded


def interior(data, mu, details=False):
    A, B = factors(data)
    C = A @ B.conj().T
    W = apply(C)
    n = float(np.vdot(C, C).real)
    q = float(np.vdot(C, W).real) / n
    G = W - q * C
    penalty = 0.0
    local_min = 1.0
    for j in range(8):
        D = np.moveaxis(C.reshape((3,) * 8), j, 0).reshape(3, -1)
        R = D @ D.conj().T / n
        eig = np.linalg.eigvalsh(R)
        # A small regularizer makes the objective differentiable even on
        # rank-deficient supports. Accuracy asserted only for the base q.
        regularizer = 1e-8
        mats = R + regularizer * np.eye(3)
        penalty -= np.log(3 * (eig + regularizer)).sum()
        local_min = min(local_min, eig[0])
        inv = np.linalg.inv(mats)
        lift = np.moveaxis((inv @ D).reshape((3,) * 8), 0, j).reshape(81, 81)
        trace = np.trace(inv @ R).real
        G += mu * (trace * C - lift)
    if details:
        return q, float(local_min)
    return q + mu * penalty, pack((2 / n) * G @ B, (2 / n) * G.conj().T @ A)


def start(rng, j):
    if j % 3 == 0:
        return initial(rng, "random", 1)
    if j % 3 == 1:
        return initial(rng, "code-tail", 0.7)
    A, B = encoded(rng, "dense-tail")
    X, Y = encoded(rng, "dense-tail")
    perm = lambda Z: Z.reshape(3, 3, 3, 3, 2).swapaxes(0, 2).reshape(81, 2)
    return pack(
        (A + perm(X)) / math.sqrt(2), (B + np.exp(0.6j) * perm(Y)) / math.sqrt(2)
    )


if __name__ == "__main__":
    rng = np.random.default_rng(82676)
    x = start(rng, 0)
    d = rng.normal(size=x.size)
    d /= np.linalg.norm(d)
    mu = 0.002
    f, g = interior(x, mu)
    assert (
        abs(
            (interior(x + 1e-5 * d, mu)[0] - interior(x - 1e-5 * d, mu)[0]) / 2e-5
            - g @ d
        )
        < 1e-7
    )
    with (Path(__file__).parent / "thick.jsonl").open("w", buffering=1) as out:
        for j in range(12):
            seed = 60017 + 3001 * j
            x = start(np.random.default_rng(seed), j)
            for mu in (0.025, 0.006, 0.0015, 0.0003, 0.00003, 0.0):
                opt = minimize(
                    (lambda xx: interior(xx, mu)) if mu else evaluate,
                    x,
                    jac=True,
                    method="L-BFGS-B",
                    options={
                        "maxiter": 160,
                        "ftol": 1e-15,
                        "gtol": 1e-10,
                        "maxcor": 14,
                    },
                )
                x = opt.x
                q, t = interior(x, mu, details=True)
                num, den = exact(x)
                if num < 0:
                    np.save(Path(__file__).parent / f"negative-thick-{j}-{mu}.npy", x)
                out.write(
                    json.dumps(
                        dict(
                            seed=seed,
                            replica=j,
                            mu=mu,
                            q=q,
                            exact=num / den,
                            numerator=str(num),
                            denominator=str(den),
                            minimum_marginal=float(t),
                            iterations=opt.nit,
                        )
                    )
                    + "\n"
                )
