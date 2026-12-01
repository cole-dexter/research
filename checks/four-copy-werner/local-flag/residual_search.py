"""Rank-three residual targeting for flags. All numerical output uses floating point."""

import time

import numpy as np
import scipy.linalg as la
from equivariant_search import compression
from flag_search import physical, random_complex
from scipy.optimize import minimize

J = np.array([[0, 1], [-1, 0]])
pauli = np.array(
    [np.eye(2), [[0, 1], [1, 0]], [[0, -1j], [1j, 0]], [[1, 0], [0, -1]]], complex
)
eta = np.diag([1, -1, -1, -1])


def q3(A):
    val = 0.0
    for mask in range(8):
        X = A.reshape((3,) * 6)
        m = 3
        for i in reversed(range(3)):
            if (mask >> i) & 1:
                X = X.trace(axis1=i, axis2=i + m)
                m -= 1
        val += (-0.5) ** mask.bit_count() * np.vdot(X, X).real
    return val


def random_chart(r, gamma):
    """Choose a rank-one oblique idempotent and nonsingular affine chart."""
    a = r.normal(size=3) + 1j * r.normal(size=3)
    a /= la.norm(a)
    b = r.normal(size=3) + 1j * r.normal(size=3)
    b -= np.vdot(a, b) * a
    b /= la.norm(b)
    b = a + gamma * b
    idx = np.argmax(abs(a))
    perm = [idx] + [i for i in range(3) if i != idx]
    alpha = a[perm] / a[idx]
    beta = b[perm].conj() * a[idx]
    z = np.r_[alpha[1:], beta[1:]]
    return np.r_[z.real, z.imag], perm


def gauge(x, p, s, K, returns=False):
    """Optimize the flag correction at this idempotent; optionally reconstruct factors."""
    z = x[:4] + 1j * x[4:]
    a = np.r_[1, z[:2]]
    b = np.r_[1 - z[:2] @ z[2:], z[2:]].conj()
    a = a[np.argsort(p)]
    b = b[np.argsort(p)]
    u0 = s * a
    v0 = b
    S = np.outer(u0, v0.conj()) - np.diag(s)
    u, l, vh = la.svd(S, check_finite=False)
    A = u[:, :2] * np.sqrt(l[:2])
    B = vh.conj().T[:, :2] * np.sqrt(l[:2])
    F = np.array([(A @ sig @ J @ B.T).ravel() for sig in pauli]).T
    M = (F.conj().T @ K @ F).real
    M = (M + M.T) * 0.5
    if not returns:
        lv = la.eigvalsh(eta, M, subset_by_index=[3, 3], check_finite=False)[0]
        return 1 / lv
    lv, basis = la.eigh(eta, M, check_finite=False)
    h = basis[:, -1] / np.sqrt(lv[-1])
    if h[0] < 0:
        h = -h
    H = np.einsum("a,aij->ij", h, pauli)
    e, U = la.eigh(H)
    G = (U * np.sqrt(e)) @ U.conj().T
    return (
        1 / lv[-1],
        np.column_stack([u0, A @ G]),
        np.column_stack([v0, B @ la.inv(G).conj().T]),
    )


def residual(r, kind, eps):
    """Perturb a rank-three Bell-site residual while retaining rank at most three."""

    def ray(k):
        v = random_complex(r, k)
        return v / la.norm(v)

    if kind == 0:
        u = np.eye(27)[:, [0, 9, 18]].astype(complex)
        v = np.eye(27)[:, [4, 13, 22]].astype(complex)
    elif kind == 1:
        u = np.kron(np.eye(3), ray(9)[:, None])
        v = np.kron(np.eye(3), ray(9)[:, None])
    else:
        u, v = [np.kron(np.eye(3), np.kron(ray(3), ray(3))[:, None]) for k in range(2)]
    for a in [u, v]:
        a += eps * random_complex(r, a.shape) / np.sqrt(54)
    X = u @ v.conj().T
    return X / la.norm(X)


def main():
    r = np.random.default_rng(458220)
    start = time.monotonic()
    candidates = []
    werr = 0
    negR = 0
    for k in range(72):
        eps = 0 if k == 0 else 10 ** r.uniform(-1.4, -0.1)
        X = residual(r, k % 3, eps)
        q = q3(X)
        if q >= 0:
            continue
        negR += 1
        U, s, Vh = la.svd(X, check_finite=False)
        U, s, V = U[:, :3], s[:3], Vh.conj().T[:, :3]
        K = compression(U.T, V.T)
        best = 1e20
        for tries in range(28):
            z, p = random_chart(r, 0 if tries % 3 == 0 else r.uniform(0, 1.8))
            h = gauge(z, p, s, K)
            if h < best:
                best, z0, p0 = h, z, p
        val, u, v = gauge(z0, p0, s, K, True)
        obj = physical((U @ u).T, (V @ v).T)
        werr = max(werr, abs(obj[0] * obj[1] - (q / 2 + val)))
        candidates.append((2 * best / -q, k, z0, p0, U, s, V, K, q))
    low = np.inf
    lowratio = np.inf
    for _, k, z0, p, U, s, V, K, q in sorted(candidates, key=lambda x: x[0])[:10]:
        res = minimize(
            gauge,
            z0,
            args=(p, s, K),
            method="BFGS",
            options={"maxiter": 80, "gtol": 5e-7},
        )
        h, u, v = gauge(res.x, p, s, K, True)
        score, cs = physical((U @ u).T, (V @ v).T)
        low = min(score, low)
        lowratio = min(2 * h / -q, lowratio)
        werr = max(werr, abs(score * cs - (q / 2 + h)))
        print(
            f"R{k} q3={q:.9g} correction={h:.9g} ratio={2 * h / -q:.8g} normalized_q4={score:.9g}",
            flush=True,
        )
    print(
        f"{negR} individually negative physical rank-three residuals, maximum consistency discrepancy {werr:.3g}; lowest normalized flag score {low:.9g}, lowest ratio {lowratio:.9g}; wall {time.monotonic() - start:.2f}"
    )
    assert werr < 1e-9


if __name__ == "__main__":
    main()
