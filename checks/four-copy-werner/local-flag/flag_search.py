"""Two-factor alternation for a four-qutrit 1+2 flag, with direct physical checks."""

import argparse
import itertools
import time

import numpy as np
import scipy.linalg as la


def reduction_map(M):
    """Three applications of X -> Tr(X) I - X/2."""
    for k in range(3):
        a, b = 3**k, 3 ** (2 - k)
        block = M.reshape(a, 3, b, a, 3, b)
        T = block.trace(axis1=1, axis2=4)
        M = (np.einsum("abcd,uv->aubcvd", T, np.eye(3)) - 0.5 * block).reshape(27, 27)
    return M


def conditional_matrix(u):
    """Quadratic form on the stacked conjugate Bob vectors for fixed Alice vectors."""
    entries = np.zeros((3, 3, 27, 27), complex)
    for a in range(3):
        for b in range(a, 3):
            entries[a, b] = reduction_map(np.outer(u[a].conj(), u[b]))
            if a != b:
                entries[b, a] = entries[a, b].conj().T
    H = -0.5 * entries
    H[0, 0] += entries[0, 0]
    H[1, 1] += entries[1, 1] + entries[2, 2]
    H[2, 2] += entries[1, 1] + entries[2, 2]
    return H.transpose(0, 2, 1, 3).reshape(81, 81)


def optimal_other(u):
    """Whiten the block norms and return the minimizing opposite-side factors."""
    a = u.copy()
    for s in (slice(1), slice(1, 3)):
        L = la.norm(a[s])
        if L < 1e-14:
            raise ValueError("lost an entire rank-one block")
        a[s] /= L
    H = conditional_matrix(a)
    val, b = la.eigh(H, subset_by_index=[0, 0], check_finite=False, driver="evr")
    return a, b[:, 0].conj().reshape(3, 27), float(val[0])


def physical(u, v):
    """Build the actual 81 by 81 matrix and evaluate all 16 physical partial traces."""
    cells = np.array(
        [
            [
                np.outer(u[i], v[j].conj())
                if (i == 0) == (j == 0)
                else np.zeros((27, 27))
                for j in range(3)
            ]
            for i in range(3)
        ]
    )
    C = cells.transpose(0, 2, 1, 3).reshape(81, 81)
    val = 0.0
    norm = np.vdot(C, C).real
    for mask in range(16):
        X = C.reshape((3,) * 8)
        m = 4
        for i in reversed(range(4)):
            if (mask >> i) & 1:
                X = X.trace(axis1=i, axis2=i + m)
                m -= 1
        val += (-0.5) ** mask.bit_count() * np.vdot(X, X).real
    return val / norm, norm


def random_complex(rng, shape):
    return rng.normal(size=shape) + 1j * rng.normal(size=shape)


def make_seed(rng, kind):
    if kind == "dense":
        return random_complex(rng, (3, 27))
    if kind == "real":
        return rng.normal(size=(3, 27)).astype(complex)
    if kind == "sparse":
        a = random_complex(rng, (3, 27))
        a *= rng.random((3, 27)) < 0.15
        return a
    if kind == "code":
        a = random_complex(rng, (3, 27))
        a *= np.array(
            [sum(w) % 3 in (0, 1) for w in itertools.product(range(3), repeat=3)]
        )
        return a
    if kind in ("near_core", "near_ghz"):
        a = np.zeros((3, 27), complex)
        if kind == "near_core":
            s = random_complex(rng, 27)
            s /= la.norm(s)
            a[0] = a[1] = s
        else:
            a[0, 0] = 1
            a[1, 13] = 1
        eps = 10 ** rng.uniform(-2, -0.1)
        return a + eps * random_complex(rng, (3, 27)) / np.sqrt(54)
    raise ValueError(kind)


def main():
    par = argparse.ArgumentParser()
    par.add_argument("--starts", type=int, default=72)
    par.add_argument("--sweeps", type=int, default=85)
    par.add_argument("--seed", type=int, default=417024)
    par.add_argument("--sec", type=float, default=95)
    args = par.parse_args()
    rng = np.random.default_rng(args.seed)
    start = time.monotonic()
    u = random_complex(rng, (3, 27))
    v = random_complex(rng, (3, 27))
    norm = (la.norm(u[:1]) * la.norm(v[:1])) ** 2 + (
        la.norm(u[1:]) * la.norm(v[1:])
    ) ** 2
    err = abs(
        physical(u, v)[0]
        - np.vdot(v.conj().ravel(), conditional_matrix(u) @ v.conj().ravel()).real
        / norm
    )
    assert err < 2e-13
    a = np.zeros((3, 27), complex)
    a[0, 0] = a[1, 0] = 1
    zero = physical(a, a)[0]
    assert zero == 0
    print(
        "settings",
        args,
        "bilinear/direct difference",
        err,
        "exact core",
        zero,
        flush=True,
    )
    lowest, biggest, updates, completed = 2.0, 0.0, 0, 0
    for run in range(args.starts):
        if time.monotonic() - start > args.sec:
            break
        kind = ["dense", "near_core", "sparse", "code", "near_ghz", "real"][run % 6]
        u = make_seed(rng, kind)
        best = np.inf
        for turn in range(args.sweeps):
            u, v, l = optimal_other(u)
            v, u, l = optimal_other(v)
            updates += 2
            if l > best + 2e-12:
                raise RuntimeError("nonmonotone eigen updates")
            if best - l < 1e-13:
                break
            best = l
        p, cs = physical(u, v)
        diff = abs(l - p)
        biggest = max(diff, biggest)
        assert abs(cs - 1) < 1e-11 and diff < 2e-12
        if p < lowest:
            lowest = p
        completed += 1
        sing = np.sort(
            [la.norm(u[:1]) * la.norm(v[:1]), la.norm(u[1:]) * la.norm(v[1:])]
        )[::-1]
        print(
            f"{run:02} {kind:10} {turn + 1:3} direct={p:.12g} eig={l:.12g} singular={sing[0]:.5g},{sing[1]:.5g}",
            flush=True,
        )
        if p < -1e-10:
            break
    print(
        f"final starts={completed} best={lowest:.13g} max_eig_error={biggest:.3g} updates={updates} wall={time.monotonic() - start:.2f}",
        flush=True,
    )


if __name__ == "__main__":
    main()
