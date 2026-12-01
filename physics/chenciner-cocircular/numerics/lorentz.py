"""Exact Hessian of G(m) = min_theta U(m, theta) by the Schur complement  H = A - B C^{-1} B^T  at the minimiser,
for the kernel k(phi) = (2 sin(phi/2))^(-s)  (Newtonian: s = 1).  Tests the Lorentzian property (exactly one positive
eigenvalue), which is equivalent to concavity of sqrt(G) on the positive orthant and implies that G has a unique
critical point on the simplex, i.e. Chenciner's question has the answer 'yes' for that n."""
import numpy as np, sys
def kfun(phi, s):
    x = 2*np.sin(phi/2); c = np.cos(phi/2)
    k = x**(-s); k1 = -s*x**(-s-1)*c; k2 = s*(s+1)*x**(-s-2)*c*c + s*x**(-s-1)*np.sin(phi/2)/2
    return k, k1, k2
def minimise(m, s, th=None, iters=200):
    n = len(m)
    if th is None: th = 2*np.pi*np.arange(n)/n
    for it in range(iters):
        ph = th[:, None]-th[None, :]; ph = np.mod(ph, 2*np.pi); np.fill_diagonal(ph, np.pi)
        k, k1, k2 = kfun(ph, s); mm = np.outer(m, m)
        g = (mm*k1); np.fill_diagonal(g, 0); grad = g.sum(1)
        C = -(mm*k2); np.fill_diagonal(C, 0); C[np.diag_indices(n)] = -C.sum(1)
        step = np.linalg.solve(C[1:, 1:], grad[1:])
        # damped Newton keeping the cyclic order
        t = 1.0
        while True:
            new = th.copy(); new[1:] -= t*step
            gaps = np.diff(np.r_[new, new[0]+2*np.pi])
            if gaps.min() > 0: break
            t *= 0.5
        th = new
        if np.abs(t*step).max() < 1e-14: break
    return th
def hessian(m, s=1.0):
    n = len(m); th = minimise(m, s)
    ph = np.mod(th[:, None]-th[None, :], 2*np.pi); np.fill_diagonal(ph, np.pi)
    k, k1, k2 = kfun(ph, s); mm = np.outer(m, m)
    A = k.copy(); np.fill_diagonal(A, 0)
    C = -(mm*k2); np.fill_diagonal(C, 0); C[np.diag_indices(n)] = -C.sum(1)
    # B[i, p] = d^2 U / dm_i dtheta_p
    K1 = k1.copy(); np.fill_diagonal(K1, 0)                    # K1[p, j] = d/dtheta_p k(theta_p - theta_j)
    B = (m[:, None]*K1).T                                      # i != p : m_p * d/dtheta_p k(theta_p - theta_i) = m_p K1[p, i]
    B[np.diag_indices(n)] = (K1*m[None, :]).sum(1)             # i = p : sum_j m_j K1[p, j]
    grad_res = np.abs(((mm*K1).sum(1))).max()
    H = A - B[:, 1:] @ np.linalg.solve(C[1:, 1:], B[:, 1:].T)
    return H, th, grad_res
if __name__ == "__main__":
    rng = np.random.default_rng(1); s = float(sys.argv[1]) if len(sys.argv) > 1 else 1.0
    print("exponent s =", s)
    for n in [3, 4, 5, 6, 7, 8, 10, 12, 16, 24, 40]:
        worst = -np.inf; cnt = {}; res = 0
        for trial in range(200 if n <= 16 else 60):
            spread = rng.choice([0.2, 1.0, 3.0, 6.0]); m = np.exp(rng.normal(0, spread, n)); m /= m.sum()
            H, th, gr = hessian(m, s); res = max(res, gr/np.abs(H).max())
            ev = np.linalg.eigvalsh(H); npos = int((ev > 1e-9*np.abs(ev).max()).sum()); cnt[npos] = cnt.get(npos, 0)+1
            worst = max(worst, ev[-2]/ev[-1])
        print("n=%2d  #positive eigenvalues histogram %s   max(second/first eigenvalue) %.3e   max gradient residual %.1e" % (n, cnt, worst, res), flush=True)
