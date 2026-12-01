"""Centred co-circular central configurations (Chenciner's question): numerical exploration.

n bodies with masses m_j > 0 at q_j = exp(i theta_j) on the unit circle, centre of mass at 0.
Central configuration: sum_{j != i} m_j (q_j - q_i)/|q_j - q_i|^3 + lam q_i = 0 for all i.
Decomposing along q_i (radial) and i q_i (tangential), with phi = theta_j - theta_i:
   radial:      sum_j m_j / (4 |sin(phi/2)|)                    = lam        (R m = lam 1)
   tangential:  sum_j m_j cos(phi/2) / (4 sin(phi/2)|sin(phi/2)|) = 0        (T m = 0, T antisymmetric)
For fixed angles this is linear in (m, lam).  Residual(theta) = min over m >= 0, sum m = 1, lam of the equation norm.
Search for zeros of the residual other than the regular n-gon."""
import numpy as np, sys
from scipy.optimize import nnls, minimize
def matrices(th):
    n = len(th); ph = th[None, :] - th[:, None]; s = np.sin(ph/2); np.fill_diagonal(s, 1.0)
    R = 1/(4*np.abs(s)); T = np.cos(ph/2)/(4*s*np.abs(s)); np.fill_diagonal(R, 0); np.fill_diagonal(T, 0)
    return R, T
def residual(th, full=False):
    n = len(th); R, T = matrices(th)
    # unknowns (m_1..m_n, lam) >= 0 ; rows: T m = 0 ; R m - lam = 0 ; W*(sum m - 1) = 0
    W = 10.0
    A = np.zeros((2*n+1, n+1)); A[:n, :n] = T; A[n:2*n, :n] = R; A[n:2*n, n] = -1; A[2*n, :n] = W
    b = np.zeros(2*n+1); b[2*n] = W
    x, rn = nnls(A, b, maxiter=2000)
    return (rn, x[:n], x[n]) if full else rn
def gaps_to_theta(g):
    return np.concatenate([[0.0], np.cumsum(g)[:-1]])
def obj(u):
    # u unconstrained -> gaps = 2 pi softmax(u)
    e = np.exp(u - u.max()); g = 2*np.pi*e/e.sum()
    if g.min() < 1e-6: return 1e3
    return residual(gaps_to_theta(g))
if __name__ == "__main__":
    n = int(sys.argv[1]); trials = int(sys.argv[2]); rng = np.random.default_rng(int(sys.argv[3]) if len(sys.argv) > 3 else 0)
    th0 = 2*np.pi*np.arange(n)/n; print("regular n-gon residual:", residual(th0))
    found = []
    for t in range(trials):
        u = rng.normal(0, rng.choice([0.2, 0.6, 1.2]), n)
        r = minimize(obj, u, method='Nelder-Mead', options=dict(xatol=1e-10, fatol=1e-14, maxiter=20000, maxfev=20000))
        r = minimize(obj, r.x, method='Nelder-Mead', options=dict(xatol=1e-12, fatol=1e-16, maxiter=20000, maxfev=20000))
        e = np.exp(r.x - r.x.max()); g = 2*np.pi*e/e.sum()
        rn, m, lam = residual(gaps_to_theta(g), True)
        found.append((r.fun, np.sort(g), np.sort(m)))
    found.sort(key=lambda f: f[0])
    reg = 2*np.pi/n
    nz = [f for f in found if f[0] < 1e-7]
    print("n =", n, "trials", trials, " converged to residual < 1e-7:", len(nz), " of which regular:", sum(1 for f in nz if np.abs(f[1]-reg).max() < 1e-4))
    for f in nz:
        if np.abs(f[1]-reg).max() >= 1e-4: print("  NON-REGULAR ZERO: res %.2e gaps %s masses %s" % (f[0], np.round(f[1], 5), np.round(f[2], 5)))
    print("  smallest residuals of non-regular local minima:", [("%.2e" % f[0], round(float(f[1].min()), 3)) for f in found if np.abs(f[1]-reg).max() >= 1e-3][:6])
