"""Unrestricted rank-two complex variational search, with independent integer replay.

Run with OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 python search.py.
C=A B*, A,B complex 81 by 2.  Both factors vary without constraints.
"""

import argparse
import json
from fractions import Fraction
from itertools import product
from pathlib import Path
import numpy as np
from scipy.optimize import minimize

HERE = Path(__file__).resolve().parent
SHAPE = (3,) * 8
INDEX = np.arange(3)
MATRIX = 81


def apply(C, t=0.5):
    """Product of four commuting I - t(partial trace followed by insertion)."""
    H = C.reshape(SHAPE).copy()
    for i in range(4):
        B = np.moveaxis(H, (i, i + 4), (0, 1))
        diag = B[0, 0] + B[1, 1] + B[2, 2]
        for r in range(3):
            B[r, r] -= t * diag
    return H.reshape(81, 81)


def factors(data):
    z = np.ascontiguousarray(data).view(np.complex128).reshape(2, 81, 2)
    return z[0], z[1]


def pack(A, B):
    return np.stack([A, B]).ravel().view(float).copy()


def evaluate(data, t=0.5):
    A, B = factors(data)
    C = A @ B.conj().T
    W = apply(C, t)
    n = np.vdot(C, C).real
    q = np.vdot(C, W).real / n
    G = 2 / n * (W - q * C)
    return q, pack(G @ B, G.conj().T @ A)


def random_unit(rng, shape):
    v = rng.standard_normal(shape) + 1j * rng.standard_normal(shape)
    return v / np.linalg.norm(v)


def encoded(rng, kind):
    """One-site projector, tails entangled across the other three sites."""
    if kind == "dense-tail":
        u, v = [random_unit(rng, 27) for _ in range(2)]
    elif kind == "code-tail":
        # Independently choose two logical vectors of the three-qutrit [[3,1,2]] code.
        basis = np.zeros((27, 3), complex)
        for s, r in product(range(3), repeat=2):
            basis[9 * r + 3 * ((r + s) % 3) + (r + 2 * s) % 3, s] = 1 / np.sqrt(3)
        u, v = [basis @ random_unit(rng, 3) for _ in range(2)]
    elif kind == "same-tail":
        u = v = random_unit(rng, 27)
    elif kind == "GHZ-tail":
        u, v = [np.zeros(27, complex) for _ in range(2)]
        j = np.array([0, 13, 26])
        u[j] = [1, 1, 1] / np.sqrt(3)
        v[j] = np.exp(2j * np.pi * np.arange(3) / 3) / np.sqrt(3)
    elif kind == "product":
        u, v = [np.zeros(27, complex) for _ in range(2)]
        u[0] = 1
        v[-1] = 1
    else:
        raise ValueError(kind)
    first = np.eye(3)[:, :2]
    return np.kron(first, u[:, None]), np.kron(first, v[:, None])


def initial(rng, kind, amplitude):
    if kind == "random":
        return pack(*[np.linalg.qr(random_unit(rng, (81, 2)))[0] for _ in range(2)])
    if kind == "GHZ-wedge":
        A, B = [np.zeros((81, 2), complex) for _ in range(2)]
        # Four-copy spin-flip wedge over |0000>, |1111> is the antisymmetric
        # GHZ-diagonal combination at even parity. Check the endpoint explicitly.
        A[0, 0] = A[40, 1] = 1
        B[0, 0] = 1
        B[40, 1] = -1
    else:
        A, B = encoded(rng, kind)
    zero = evaluate(pack(A, B))[0]
    assert abs(zero) < 2e-14, (kind, zero)
    for Z in [A, B]:
        noise = random_unit(rng, Z.shape)
        # Remove rotations within the old two-plane: initial displacements
        # actually leave each support. Later gradient steps are unrestricted.
        noise = noise - Z @ (Z.conj().T @ noise)
        Z += amplitude * np.sqrt(2) * noise / np.linalg.norm(noise)
    return pack(A, B)


def exact(data, bits=None, t=Fraction(1, 2)):
    """Return integer numerator/denominator of the normalized endpoint expectation.

    Gaussian integer arithmetic, direct traces over all 16 subsets, no application
    of the floating point gradient operator and no cancellation by tolerance.
    """
    A, B = factors(data)
    if bits is None:
        # A finite double is itself an exact dyadic rational. Use one common
        # scale, recover its full numerator, and keep every subsequent sum in Z.
        fractions = [float(x).as_integer_ratio() for x in data]
        common = max(d for _, d in fractions)
        z = np.array([n * (common // d) for n, d in fractions], dtype=object).reshape(
            2, 81, 2, 2
        )
        ar, ai, br, bi = z[0, :, :, 0], z[0, :, :, 1], z[1, :, :, 0], z[1, :, :, 1]
    else:

        def sub(M):
            return np.rint((2**bits) * M).astype(np.int64).astype(object)

        ar, ai, br, bi = [sub(M) for M in (A.real, A.imag, B.real, B.imag)]
    cr, ci = ar @ br.T + ai @ bi.T, ai @ br.T - ar @ bi.T
    num = 0
    for mask in range(16):
        h = mask.bit_count()
        re, im = cr.reshape(SHAPE), ci.reshape(SHAPE)
        left = 4
        for site in reversed(range(4)):
            if mask & (1 << site):
                re = np.trace(re, axis1=site, axis2=site + left)
                im = np.trace(im, axis1=site, axis2=site + left)
                left -= 1
        n = int(np.sum(re * re + im * im))
        if mask == 0:
            norm = n
        num += (-t.numerator) ** h * t.denominator ** (4 - h) * n
    return num, t.denominator**4 * norm


def run(i, kind, scale, seed, maxiter, track=False):
    rng = np.random.default_rng(seed)
    data = initial(rng, kind, scale)
    init = evaluate(data)[0]
    if track:
        for t in (0.53, 0.51, 0.502):
            result = minimize(
                evaluate,
                data,
                args=(t,),
                jac=True,
                method="L-BFGS-B",
                options={"maxiter": 65, "gtol": 1e-11, "ftol": 3e-15, "maxcor": 12},
            )
            data = result.x
    result = minimize(
        evaluate,
        data,
        jac=True,
        method="L-BFGS-B",
        options={
            "maxiter": maxiter,
            "gtol": 2e-12,
            "ftol": 1e-18,
            "maxcor": 16,
            "maxls": 35,
        },
    )
    num, den = exact(result.x)
    if num < 0:
        np.save(HERE / f"negative-{i}.npy", result.x)
    return dict(
        i=i,
        kind=kind,
        scale=scale,
        seed=seed,
        track=track,
        initial=init,
        final=float(result.fun),
        exact=num / den,
        numerator=str(num),
        denominator=str(den),
        iterations=result.nit,
        evaluations=result.nfev,
        success=bool(result.success),
        gradient_inf=float(np.max(np.abs(result.jac))),
    )


def checks():
    rng = np.random.default_rng(776)
    x = initial(rng, "random", 1)
    direction = rng.normal(size=x.shape)
    direction /= np.linalg.norm(direction)
    q, g = evaluate(x)
    delta = 1e-5
    dq = (evaluate(x + delta * direction)[0] - evaluate(x - delta * direction)[0]) / (
        2 * delta
    )
    assert abs(dq - g @ direction) < 1e-8
    num, den = exact(x)
    assert abs(num / den - q) < 1e-8
    a, b = encoded(rng, "product")
    assert exact(pack(a, b))[0] == 0
    assert evaluate(pack(a, b), 0.51)[0] < -0.0199999
    assert Fraction(*exact(pack(a, b), t=Fraction(51, 100))) == Fraction(-1, 50)


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--seeds", type=int, default=4)
    parser.add_argument("--first", type=int, default=0)
    parser.add_argument("--maxiter", type=int, default=150)
    parser.add_argument("--file", default="results.jsonl")
    args = parser.parse_args()
    checks()
    out = HERE / args.file
    with out.open("w", buffering=1) as f:
        for j in range(args.first, args.first + args.seeds):
            rows = [
                (kind, amp)
                for kind in (
                    "code-tail",
                    "dense-tail",
                    "same-tail",
                    "GHZ-tail",
                    "product",
                    "GHZ-wedge",
                )
                for amp in (0.035, 0.35, 1.0)
            ]
            rows.append(("random", 1.0))
            for k, (kind, scale) in enumerate(rows):
                i = 19 * j + k
                result = run(
                    i,
                    kind,
                    scale,
                    20261201 + 104729 * j + 37 * k,
                    args.maxiter,
                    j % 4 == 3,
                )
                f.write(json.dumps(result) + "\n")
                print(
                    i,
                    kind,
                    scale,
                    result["final"],
                    result["exact"],
                    result["iterations"],
                    flush=True,
                )
