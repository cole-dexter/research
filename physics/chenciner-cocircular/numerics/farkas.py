"""Infeasibility certificates.  For angles theta, a positive solution m of  T m = 0, R m = lam 1  is impossible if there
are y, z with sum(z) = 0 and  w = R z - T y > 0 componentwise  (then w.m > 0 but w.m = y.Tm + z.Rm = lam sum z = 0;
T is antisymmetric, R symmetric).  LP: maximise t subject to w_j >= t * colscale_j, |y_i|, |z_i| <= 1, sum z = 0."""
import numpy as np, sys
from scipy.optimize import linprog
from explore import matrices, gaps_to_theta
def certificate(th):
    n = len(th); R, T = matrices(th)
    cs = np.abs(R).sum(0) + np.abs(T).sum(0)          # column scales
    # variables (y, z, t); maximise t
    A = np.hstack([T, -R, cs[:, None]])               # -(Rz - Ty) + t cs <= 0  ->  T y - R z + t cs <= 0
    res = linprog(c=np.r_[np.zeros(2*n), -1.0], A_ub=A, b_ub=np.zeros(n), A_eq=np.r_[np.zeros(n), np.ones(n), 0.0][None, :], b_eq=[0.0],
                  bounds=[(-1, 1)]*(2*n) + [(None, None)], method='highs')
    return (-res.fun, res.x[:n], res.x[n:2*n]) if res.status == 0 else (np.nan, None, None)
if __name__ == "__main__":
    n = int(sys.argv[1]); rng = np.random.default_rng(0); reg = 2*np.pi/n
    print("random gap vectors (Dirichlet): quantiles of t")
    ts = []
    for _ in range(600):
        g = 2*np.pi*rng.dirichlet(np.ones(n)*rng.choice([0.5, 1, 3])); ts.append(certificate(gaps_to_theta(g))[0])
    ts = np.array(ts); print("  min %.3e  1%% %.3e  10%% %.3e  median %.3e   fraction with t <= 1e-9: %.3f" % (np.nanmin(ts), np.nanquantile(ts, .01), np.nanquantile(ts, .1), np.nanmedian(ts), np.mean(ts <= 1e-9)))
    print("near the regular n-gon: t versus distance d (random directions, min/median over 40)")
    for d in [0.3, 0.1, 0.03, 0.01, 0.003, 0.001]:
        v = []
        for _ in range(40):
            u = rng.normal(size=n); u -= u.mean(); u *= d/np.linalg.norm(u); v.append(certificate(gaps_to_theta(reg+u))[0])
        print("  d=%.3f  min t %.3e  median %.3e   min t/d %.3e  min t/d^2 %.3e" % (d, np.min(v), np.median(v), np.min(v)/d, np.min(v)/d**2))
    print("near collisions: one gap = eps, others random")
    for eps in [0.1, 0.01, 0.001, 1e-5]:
        v = []
        for _ in range(40):
            g = rng.dirichlet(np.ones(n-1))*(2*np.pi-eps); g = np.r_[eps, g]; v.append(certificate(gaps_to_theta(g))[0])
        print("  eps=%.0e  min t %.3e  median %.3e" % (eps, np.nanmin(v), np.nanmedian(v)))
