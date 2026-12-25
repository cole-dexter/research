# Multiplane point-mass lens: lens map, cleared-denominator polynomials, fast complete solver (floating point).
#
# Lens equation (x = image position in the first plane, complex; bar = complex conjugate):
#   x_1 = x,   a_j = conj( R_j(x_j) ),  R_j(u) = sum_l m_{j,l} / (u - p_{j,l})
#   x_k = x - sum_{j<k} beta_{jk} a_j ,          y = x - sum_j a_j
# Two planes: beta = beta_12 in (0,1).  Three planes: beta_{jk} = (t_k - t_j) / (t_k (1 - t_j)), 0<t1<t2<t3<1
# (t = comoving distance of the plane / comoving distance of the source, flat universe).
#
# A lens is a dict: {"m": [[..],[..]], "p": [[complex..],[..]], "beta": b} (two planes)
#               or  {"m": [[m1],[m2],[m3]], "p": [[p1],[p2],[p3]], "t": [t1,t2,t3]} (three planes), plus "y".
import numpy as np
from scipy.linalg import eig


def betas(L):
    K = len(L["m"])
    B = np.zeros((K, K))
    if K == 1:
        return B
    if K == 2:
        B[0, 1] = L["beta"]
    else:
        t = L["t"]
        for j in range(K):
            for k in range(j + 1, K):
                B[j, k] = (t[k] - t[j]) / (t[k] * (1 - t[j]))
    return B


def fmap(x, L, B=None):
    """lens map eta(x) - y for an array of complex x (numpy)."""
    if B is None:
        B = betas(L)
    K = len(L["m"])
    x = np.asarray(x, dtype=complex)
    a = []
    for k in range(K):
        xk = x.copy()
        for j in range(k):
            xk = xk - B[j, k] * a[j]
        R = np.zeros_like(x)
        for m, p in zip(L["m"][k], L["p"][k]):
            R = R + m / (xk - p)
        a.append(np.conj(R))
    return x - sum(a) - L["y"]


def fjac(x, L, B=None, h=1e-7):
    """f, and Wirtinger derivatives f_x, f_xbar by analytic chain rule (two or three planes)."""
    if B is None:
        B = betas(L)
    K = len(L["m"])
    x = np.asarray(x, dtype=complex)
    one = np.ones_like(x)
    zero = np.zeros_like(x)
    # for each plane: x_k, d x_k/dx, d x_k/dxbar ; a_j = conj(R_j(x_j)); da_j/dx = conj(R_j') * conj(dx_j/dxbar), da_j/dxbar = conj(R_j') conj(dx_j/dx)
    a = []; ax = []; ab = []
    for k in range(K):
        xk = x.copy(); dx = one.copy(); db = zero.copy()
        for j in range(k):
            xk = xk - B[j, k] * a[j]; dx = dx - B[j, k] * ax[j]; db = db - B[j, k] * ab[j]
        R = np.zeros_like(x); Rp = np.zeros_like(x)
        for m, p in zip(L["m"][k], L["p"][k]):
            d = xk - p
            R = R + m / d; Rp = Rp - m / (d * d)
        a.append(np.conj(R)); ax.append(np.conj(Rp) * np.conj(db)); ab.append(np.conj(Rp) * np.conj(dx))
    f = x - sum(a) - L["y"]
    fx = one - sum(ax)
    fb = -sum(ab)
    return f, fx, fb


def newton(x, L, B=None, it=40):
    if B is None:
        B = betas(L)
    x = np.array(x, dtype=complex)
    for _ in range(it):
        f, fx, fb = fjac(x, L, B)
        det = (fx * np.conj(fx) - fb * np.conj(fb)).real
        det = np.where(np.abs(det) < 1e-300, 1e-300, det)
        dx = (np.conj(fx) * f - fb * np.conj(f)) / det
        x = x - dx
    return x


# ---------------------------------------------------------------- polynomials in (z, w), w standing for conj(z)
class P2:
    """bivariate polynomial, c[i, j] = coefficient of z^i w^j (complex floats)."""
    __slots__ = ("c",)

    def __init__(self, c):
        self.c = np.atleast_2d(np.asarray(c, dtype=complex))

    def __add__(self, o):
        o = o if isinstance(o, P2) else P2([[o]])
        s = (max(self.c.shape[0], o.c.shape[0]), max(self.c.shape[1], o.c.shape[1]))
        r = np.zeros(s, complex)
        r[: self.c.shape[0], : self.c.shape[1]] += self.c
        r[: o.c.shape[0], : o.c.shape[1]] += o.c
        return P2(r)

    __radd__ = __add__

    def __neg__(self):
        return P2(-self.c)

    def __sub__(self, o):
        return self + (-(o if isinstance(o, P2) else P2([[o]])))

    def __rsub__(self, o):
        return (-self) + o

    def __mul__(self, o):
        if not isinstance(o, P2):
            return P2(self.c * o)
        a, b = self.c, o.c
        r = np.zeros((a.shape[0] + b.shape[0] - 1, a.shape[1] + b.shape[1] - 1), complex)
        for i in range(a.shape[0]):
            for j in range(a.shape[1]):
                if a[i, j] != 0:
                    r[i : i + b.shape[0], j : j + b.shape[1]] += a[i, j] * b
        return P2(r)

    __rmul__ = __mul__


def build_P(L, ring=None):
    """Cleared-denominator polynomial P(z,w) of the lens equation z - y - sum_j conj(R_j) = 0.
    ring = (z, w, const) lets the same formulas run over exact rings (see exact.py).
    const(c) must map a Python complex/real parameter to a ring element; cj(c) gives its conjugate."""
    if ring is None:
        z = P2([[0], [1]]); w = P2([[0, 1]])
        const = lambda c: P2([[c]])
        cj = lambda c: np.conj(c)
    else:
        z, w, const, cj = ring
    K = len(L["m"])
    one = const(1)
    y = L["y"]
    if K == 1:
        m1, p1 = L["m"][0], L["p"][0]
        g1 = len(m1)
        D1b = one
        for p in p1:
            D1b = D1b * (w - const(cj(p)))
        N1b = const(0)
        for k in range(g1):
            t_ = const(m1[k])
            for l in range(g1):
                if l != k:
                    t_ = t_ * (w - const(cj(p1[l])))
            N1b = N1b + t_
        return (z - const(y)) * D1b - N1b
    if K == 2:
        m1, p1, m2, p2, beta = L["m"][0], L["p"][0], L["m"][1], L["p"][1], L["beta"]
        g1 = len(m1); g2 = len(m2)

        def prod(lst):
            r = one
            for t in lst:
                r = r * t
            return r

        D1 = prod([z - const(p) for p in p1])
        N1 = const(0)
        for k in range(g1):
            N1 = N1 + const(m1[k]) * prod([z - const(p1[l]) for l in range(g1) if l != k])
        D1b = prod([w - const(cj(p)) for p in p1])
        N1b = const(0)
        for k in range(g1):
            N1b = N1b + const(m1[k]) * prod([w - const(cj(p1[l])) for l in range(g1) if l != k])
        e = [(w - const(cj(p2[l]))) * D1 - const(beta) * N1 for l in range(g2)]
        E = prod(e)
        S = const(0)
        for l in range(g2):
            S = S + const(m2[l]) * prod([e[k] for k in range(g2) if k != l])
        return (z - const(y)) * D1b * E - N1b * E - D1b * D1 * S
    if K == 3:
        assert all(len(mm) == 1 for mm in L["m"])
        m1, m2, m3 = [const(mm[0]) for mm in L["m"]]
        p1, p2, p3 = [pp[0] for pp in L["p"]]
        t = L["t"]
        b = lambda j, k: const((t[k] - t[j]) / (t[k] * (1 - t[j])))      # works for floats and Fractions
        b12, b13, b23 = b(0, 1), b(0, 2), b(1, 2)
        zp1 = z - const(p1); wp1 = w - const(cj(p1))
        e2 = (w - const(cj(p2))) * zp1 - b12 * m1
        e2b = (z - const(p2)) * wp1 - b12 * m1
        e3 = (w - const(cj(p3))) * zp1 * e2b - b13 * m1 * e2b - b23 * m2 * wp1 * zp1
        return ((z - const(y)) * wp1 - m1) * e2 * e3 - m2 * zp1 * wp1 * e3 - m3 * zp1 * wp1 * e2b * e2
    raise ValueError


def all_solutions(L, robust=True):
    """All finite solutions (z, w) of P(z,w) = 0, Q(z,w) = conj(P)(w,z) = 0 by a Sylvester-matrix pencil.
    Returns arrays z, w (complex). Floating point; spurious solutions (poles) are included."""
    P = build_P(L).c
    Q = np.conj(P.T)
    n = P.shape[1] - 1; m = Q.shape[1] - 1          # degrees in w
    while n > 0 and np.all(np.abs(P[:, n]) < 1e-300):
        n -= 1
    while m > 0 and np.all(np.abs(Q[:, m]) < 1e-300):
        m -= 1
    d = max(P.shape[0], Q.shape[0]) - 1               # degree in z
    N = n + m
    S = np.zeros((d + 1, N, N), complex)
    for r in range(m):                                # rows w^(m-1-r) * P
        for j in range(n + 1):
            S[: P.shape[0], r, r + (n - j)] = P[:, j]
    for r in range(n):
        for j in range(m + 1):
            S[: Q.shape[0], m + r, r + (m - j)] = Q[:, j]
    A = np.zeros((N * d, N * d), complex); Bm = np.eye(N * d, dtype=complex)
    for k in range(d - 1):
        A[k * N : (k + 1) * N, (k + 1) * N : (k + 2) * N] = np.eye(N)
    for k in range(d):
        A[(d - 1) * N :, k * N : (k + 1) * N] = -S[k]
    Bm[(d - 1) * N :, (d - 1) * N :] = S[d]
    vals, vecs = eig(A, Bm)
    ok = np.isfinite(vals) & (np.abs(vals) < 1e8)
    vals = vals[ok]; vecs = vecs[:, ok]
    # pick the block of the eigenvector with the largest norm (blocks are z^k v)
    blocks = vecs.reshape(d, N, -1)
    kbest = np.argmax(np.linalg.norm(blocks, axis=1), axis=0)
    v = blocks[kbest, :, np.arange(blocks.shape[2])].T    # N x nvals
    # v ~ (w^(N-1), ..., w, 1): take the ratio of the two largest consecutive entries
    av = np.abs(v)
    i0 = np.argmax(av[:-1] * (av[1:] > 0), axis=0)
    cols = np.arange(v.shape[1])
    with np.errstate(divide="ignore", invalid="ignore"):
        w = v[i0, cols] / v[i0 + 1, cols]
    if not robust:
        return vals, w
    # second candidate for w: the root of P(z, .) at which |Q| is smallest (helps for clustered eigenvalues)
    zs = [vals]; ws = [w]
    w2 = np.empty_like(vals)
    for i, zz in enumerate(vals):
        pz = np.polynomial.polynomial.polyval(zz, P[:, : n + 1])          # coefficients in w (ascending)
        qz = np.polynomial.polynomial.polyval(zz, Q[:, : m + 1])
        try:
            r = np.roots(pz[::-1])
        except Exception:
            r = np.array([])
        if len(r) == 0:
            w2[i] = np.nan; continue
        qv = np.abs(np.polyval(qz[::-1], r))
        w2[i] = r[np.argmin(qv)]
    return np.concatenate([vals, vals]), np.concatenate([w, w2])


def rational_residual(z, w, L, B=None):
    """Residuals of the rational system with z, w independent: F1 = z - y - sum conj-type terms, F2 its mirror.
    Returns (|F1|+|F2|, smallest |denominator|)."""
    if B is None:
        B = betas(L)
    K = len(L["m"])
    z = np.asarray(z, complex); w = np.asarray(w, complex)
    A = []; Ab = []          # A_j = R_j(z_j) ; Ab_j = Rbar_j(w_j)
    dmin = np.full(z.shape, np.inf)
    for k in range(K):
        zk = z.copy(); wk = w.copy()
        for j in range(k):
            zk = zk - B[j, k] * Ab[j]; wk = wk - B[j, k] * A[j]
        R = np.zeros_like(z); Rb = np.zeros_like(z)
        for mm, p in zip(L["m"][k], L["p"][k]):
            d1 = zk - p; d2 = wk - np.conj(p)
            dmin = np.minimum(dmin, np.minimum(np.abs(d1), np.abs(d2)))
            R = R + mm / d1; Rb = Rb + mm / d2
        A.append(R); Ab.append(Rb)
    F1 = z - L["y"] - sum(Ab)
    F2 = w - np.conj(L["y"]) - sum(A)
    return np.abs(F1) + np.abs(F2), dmin


def polish_complex(z, w, L, B=None, it=12, h=1e-6):
    """Newton polish of the rational system in two complex variables (numerical Jacobian)."""
    if B is None:
        B = betas(L)

    def F(z, w):
        K = len(L["m"]); A = []; Ab = []
        for k in range(K):
            zk = z.copy(); wk = w.copy()
            for j in range(k):
                zk = zk - B[j, k] * Ab[j]; wk = wk - B[j, k] * A[j]
            R = 0; Rb = 0
            for mm, p in zip(L["m"][k], L["p"][k]):
                R = R + mm / (zk - p); Rb = Rb + mm / (wk - np.conj(p))
            A.append(R); Ab.append(Rb)
        return z - L["y"] - sum(Ab), w - np.conj(L["y"]) - sum(A)

    z = np.array(z, complex); w = np.array(w, complex)
    with np.errstate(all="ignore"):
        for _ in range(it):
            f1, f2 = F(z, w)
            hz = h * (1 + np.abs(z)); hw = h * (1 + np.abs(w))
            a1, a2 = F(z + hz, w); b1, b2 = F(z, w + hw)
            j11 = (a1 - f1) / hz; j21 = (a2 - f2) / hz; j12 = (b1 - f1) / hw; j22 = (b2 - f2) / hw
            det = j11 * j22 - j12 * j21
            dz = (j22 * f1 - j12 * f2) / det; dw = (-j21 * f1 + j11 * f2) / det
            good = np.isfinite(dz) & np.isfinite(dw)
            z = np.where(good, z - dz, z); w = np.where(good, w - dw, w)
    return z, w


def solve(L, full=False):
    """Complete image search. Returns (images, info).
    images: array of complex image positions (nondegenerate real solutions).
    info: dict with ngen = number of genuine complex solutions found (to compare with the BKK count),
          gap = smallest |w - conj z| among genuine non-real solutions (distance to reality of the next pair),
          mindet = smallest |Jacobian determinant| among the images."""
    B = betas(L)
    z, w = all_solutions(L)
    good = np.isfinite(z) & np.isfinite(w)
    z = z[good]; w = w[good]
    z, w = polish_complex(z, w, L, B)
    with np.errstate(all="ignore"):
        res, dmin = rational_residual(z, w, L, B)
    scale = 1 + np.abs(z) + np.abs(w)
    gen = np.isfinite(res) & (res < 1e-8 * scale) & (dmin > 1e-9)
    z = z[gen]; w = w[gen]
    # dedupe genuine solutions
    keep = []
    for i in range(len(z)):
        if all(abs(z[i] - z[k]) + abs(w[i] - w[k]) > 1e-7 * (1 + abs(z[i])) for k in keep):
            keep.append(i)
    z = z[keep]; w = w[keep]
    dist = np.abs(w - np.conj(z))
    real = dist < 1e-7 * (1 + np.abs(z))
    imgs = z[real]
    if len(imgs):
        imgs = newton(imgs, L, B, it=5)
        f, fx, fb = fjac(imgs, L, B)
        det = (np.abs(fx) ** 2 - np.abs(fb) ** 2)
        okk = (np.abs(f) < 1e-10 * (1 + np.abs(imgs)))
        imgs = imgs[okk]; det = det[okk]
    else:
        det = np.array([])
    nr = dist[~real]
    info = dict(ngen=len(z), gap=float(nr.min()) if len(nr) else np.inf,
                mindet=float(np.abs(det).min()) if len(det) else np.inf,
                npos=int((det > 0).sum()), nneg=int((det < 0).sum()))
    if full:
        info["z"] = z; info["w"] = w; info["det"] = det
    return imgs, info


BKK = {(1, 1): 6, (1, 2): 14, (2, 1): 14, (2, 2): 33, (1, 3): 26, (3, 1): 26, (1, 1, 1): 18, (2,): 5, (3,): 10}


def to_json(L):
    d = {"m": [list(map(float, mm)) for mm in L["m"]],
         "p": [[[complex(q).real, complex(q).imag] for q in pp] for pp in L["p"]],
         "y": [complex(L["y"]).real, complex(L["y"]).imag]}
    if "beta" in L:
        d["beta"] = float(L["beta"])
    if "t" in L:
        d["t"] = list(map(float, L["t"]))
    return d


def from_json(d):
    L = {"m": [list(mm) for mm in d["m"]], "p": [[complex(a, b) for a, b in pp] for pp in d["p"]],
         "y": complex(*d["y"])}
    if "beta" in d:
        L["beta"] = d["beta"]
    if "t" in d:
        L["t"] = list(d["t"])
    return L
