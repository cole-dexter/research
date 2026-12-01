"""Variational reformulation.  For masses m > 0 and a fixed cyclic order on the unit circle let
    U(m, theta) = sum_{i<j} m_i m_j / r_ij,   r_ij = 2 sin(phi_ij/2),      G(m) = min_theta U(m, theta).
U(m, .) is strictly convex in the gaps (Cors-Hall-Roberts), so the minimiser theta_m is unique, and
dU/dtheta = 0 are the tangential equations.  By the envelope theorem dG/dm_i = sum_j m_j / r_ij (theta_m), so
    (m, theta_m) is a centred co-circular central configuration  <=>  grad G(m) is proportional to (1,...,1)
                                                                 <=>  m is a critical point of G on the simplex sum m = const.
G is homogeneous of degree 2 and invariant under the dihedral group acting on the labels.
Test: signature of the Hessian of G (is sqrt(G) concave, i.e. Hessian Lorentzian?), and concavity of sqrt(G) along segments."""
import numpy as np, sys
from scipy.optimize import minimize
def U_and_grad(g, m):
    n = len(m); th = np.concatenate([[0.0], np.cumsum(g)[:-1]])
    ph = th[None, :]-th[:, None]; s = np.abs(np.sin(ph/2)); np.fill_diagonal(s, 1.0)
    W = np.outer(m, m)/(2*s); np.fill_diagonal(W, 0); return W.sum()/2
def G(m, x0=None):
    n = len(m)
    def f(u):
        e = np.exp(u-u.max()); g = 2*np.pi*e/e.sum(); return U_and_grad(g, m)
    best = None
    for start in ([np.zeros(n)] if x0 is None else [x0]):
        r = minimize(f, start, method='BFGS', options=dict(gtol=1e-12, maxiter=2000))
        r = minimize(f, r.x, method='Nelder-Mead', options=dict(xatol=1e-13, fatol=1e-15, maxiter=20000, maxfev=40000))
        best = r
    return best.fun, best.x
def hessG(m, h=2e-3):
    n = len(m); H = np.zeros((n, n)); g0, x0 = G(m)
    for i in range(n):
        for j in range(i, n):
            def val(a, b):
                mm = m.copy(); mm[i] += a; mm[j] += b; return G(mm, x0)[0]
            if i == j: H[i, i] = (val(h, 0) - 2*g0 + val(-h, 0))/h**2
            else: H[i, j] = H[j, i] = (val(h, h) - val(h, -h) - val(-h, h) + val(-h, -h))/(4*h*h)
    return H
if __name__ == "__main__":
    rng = np.random.default_rng(0)
    for n in [3, 4, 5, 6, 7, 8, 10]:
        ev = np.linalg.eigvalsh(hessG(np.ones(n)))
        out = "n=%2d equal masses: Hessian eigenvalues of G: #positive %d  top two %s" % (n, (ev > 1e-6).sum(), np.round(ev[-2:], 4))
        worst = 0; npos = []
        for _ in range(6 if n <= 7 else 3):
            m = rng.dirichlet(np.ones(n)*2)*n; e2 = np.linalg.eigvalsh(hessG(m)); npos.append(int((e2 > 1e-5*abs(e2).max()).sum())); worst = max(worst, e2[-2]/e2[-1])
        print(out, "| random masses: #positive eigenvalues", npos, " max (2nd/1st) %.4f" % worst, flush=True)
