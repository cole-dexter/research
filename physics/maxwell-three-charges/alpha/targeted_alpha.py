"""Targeted search for more than 4 equilibria (two minima) for the potentials sum zeta_i r^(-2 alpha).
Sample a triangle and a point x with |m(x)| < t = alpha/(alpha+1) (so x is a minimum for zeta = Phi(x) = [lambda_i r_i^(2 alpha+2)]),
then count all equilibria of V_zeta by multi-start Newton."""
import numpy as np, numba as nb, sys, time
from count_equilibria import equilibria
@nb.njit(parallel=True, cache=True)
def run(S, al, n):
    m = S.shape[0]; res = np.zeros((m, 3)); t = al/(al+1.0)
    for q in nb.prange(m):
        a = S[q,0]; b = S[q,1]; l1 = S[q,2]; l2 = S[q,3]; l3 = 1.0-l1-l2
        x = l2 + l3*a; y = l3*b
        r1 = np.sqrt(x*x+y*y); r2 = np.sqrt((x-1)**2+y*y); r3 = np.sqrt((x-a)**2+(y-b)**2)
        mr = l1*(x*x-y*y)/r1**2 + l2*((x-1)**2-y*y)/r2**2 + l3*((x-a)**2-(y-b)**2)/r3**2
        mi = l1*(2*x*y)/r1**2 + l2*(2*(x-1)*y)/r2**2 + l3*(2*(x-a)*(y-b))/r3**2
        if mr*mr+mi*mi >= t*t:
            res[q,0] = -1; continue
        p = 2*al+2
        z1 = l1*r1**p; z2 = l2*r2**p; z3 = l3*r3**p
        out = np.zeros((16, 4))
        c = equilibria(a, b, z1/z3, z2/z3, 1.0, al, n, out)
        mi_ = 0
        for k in range(min(c, 16)):
            if out[k,2] > 0: mi_ += 1
        res[q,0] = c; res[q,1] = mi_
    return res
if __name__ == "__main__":
    M = int(float(sys.argv[1])); n = int(sys.argv[2]) if len(sys.argv) > 2 else 24
    rng = np.random.default_rng(0)
    for al in [0.6, 0.75, 1.0, 1.5, 2.0, 3.0, 5.0]:
        a = rng.uniform(0, 0.5, M); bmax = np.sqrt(1-(1-a)**2); b = bmax*np.exp(rng.uniform(np.log(2e-2), 0, M))
        lam = rng.dirichlet([1, 1, 1], M); S = np.stack([a, b, lam[:,0], lam[:,1]], 1)
        t0 = time.time(); r = run(S, al, n); inD = r[:,0] >= 0
        u, c = np.unique(r[inD,0], return_counts=True); two = inD & (r[:,1] >= 2)
        print("alpha %.2f  in D*: %d  counts %s  samples with >=2 minima: %d  (%.0fs)" % (al, inD.sum(), dict(zip(u.astype(int).tolist(), c.tolist())), two.sum(), time.time()-t0), flush=True)
        if two.any():
            for i in np.where(two)[0][:5]: print("   CANDIDATE a=%.6f b=%.6f lam=(%.6f,%.6f) count=%d minima=%d" % (S[i,0], S[i,1], S[i,2], S[i,3], r[i,0], r[i,1]))
