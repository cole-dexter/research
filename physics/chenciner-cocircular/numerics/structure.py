import numpy as np, sys
from scipy.optimize import linprog
from explore import matrices, gaps_to_theta
def lp(th, mode):
    n = len(th); R, T = matrices(th); cs = np.abs(R).sum(0)+np.abs(T).sum(0)
    A = np.hstack([T, -R, cs[:, None]])
    by = (0, 0) if mode == 'zonly' else (-1, 1); bz = (0, 0) if mode == 'yonly' else (-1, 1)
    res = linprog(c=np.r_[np.zeros(2*n), -1.0], A_ub=A, b_ub=np.zeros(n), A_eq=np.r_[np.zeros(n), np.ones(n), 0.0][None, :], b_eq=[0.0],
                  bounds=[by]*n+[bz]*n+[(None, None)], method='highs')
    return -res.fun if res.status == 0 else np.nan
rng = np.random.default_rng(0)
for n in (5, 7, 9, 12):
    out = {m: [] for m in ('both', 'yonly', 'zonly')}
    for _ in range(300):
        g = 2*np.pi*rng.dirichlet(np.ones(n)*rng.choice([1, 3, 10, 50])); th = gaps_to_theta(g)
        for m in out: out[m].append(lp(th, m))
    print("n=%d  fraction certified: both %.3f  y only (tangential equations alone) %.3f  z only (radial equations alone) %.3f   min t: both %.2e yonly %.2e zonly %.2e"
          % (n, np.mean(np.array(out['both']) > 1e-9), np.mean(np.array(out['yonly']) > 1e-9), np.mean(np.array(out['zonly']) > 1e-9), np.min(out['both']), np.min(out['yonly']), np.min(out['zonly'])), flush=True)
