"""Importance-sampled counterexample search for the three-charge Maxwell conjecture.

Key reformulation (Coulomb, charges at p_1,p_2,p_3, x in the open triangle with barycentric
coordinates lambda_i and distances r_i):  grad V_zeta(x) = 0  <=>  zeta_i proportional to lambda_i r_i^3.
So Phi(x) = [lambda_i r_i^3] maps the triangle onto the charge simplex and the equilibria of V_zeta are
exactly Phi^{-1}(zeta).  With zeta = Phi(x) the planar Hessian is 3M - I, M = sum lambda_i u_i u_i^T
(u_i unit vectors from p_i to x), so x is a local minimum iff det M = sum_{i<j} lambda_i lambda_j sin^2(theta_ij) > 2/9.
Maxwell's bound 4 <=> Phi is injective on D* = {det M > 2/9}.
Here: sample a shape and a point x in D*, set zeta = Phi(x), and count all equilibria of V_zeta."""
import numpy as np, numba as nb, sys, time
from count_equilibria import equilibria

@nb.njit(parallel=True, cache=True)
def run(S, n):
    m = S.shape[0]; res = np.zeros((m, 4))
    for t in nb.prange(m):
        a = S[t,0]; b = S[t,1]; l1 = S[t,2]; l2 = S[t,3]; l3 = 1.0 - l1 - l2
        x = l2 + l3*a; y = l3*b
        r1 = np.sqrt(x*x+y*y); r2 = np.sqrt((x-1)**2+y*y); r3 = np.sqrt((x-a)**2+(y-b)**2)
        u1x = x/r1; u1y = y/r1; u2x = (x-1)/r2; u2y = y/r2; u3x = (x-a)/r3; u3y = (y-b)/r3
        s12 = (u1x*u2y-u1y*u2x)**2; s13 = (u1x*u3y-u1y*u3x)**2; s23 = (u2x*u3y-u2y*u3x)**2
        dM = l1*l2*s12 + l1*l3*s13 + l2*l3*s23
        res[t,3] = dM
        if dM <= 2.0/9.0:
            res[t,0] = -1; continue
        z1 = l1*r1**3; z2 = l2*r2**3; z3 = l3*r3**3
        out = np.zeros((16, 4))
        c = equilibria(a, b, z1/z3, z2/z3, 1.0, 0.5, n, out)
        mi = 0
        for k in range(min(c, 16)):
            if out[k,2] > 0: mi += 1
        res[t,0] = c; res[t,1] = mi
    return res

if __name__ == "__main__":
    m = int(float(sys.argv[1])); seed = int(sys.argv[2]); n = int(sys.argv[3]) if len(sys.argv) > 3 else 24
    rng = np.random.default_rng(seed); t0 = time.time(); tot = {}; hits = []; nd = 0
    for chunk in range(0, m, 400000):
        k = min(400000, m - chunk)
        # shape: longest side p1p2 = 1, p3 in the lens, a <= 1/2 (all shapes up to similarity + relabeling), b log-spread
        a = rng.uniform(0, 0.5, k); bmax = np.sqrt(1 - (1-a)**2)
        b = bmax*np.exp(rng.uniform(np.log(1e-3), 0, k))
        lam = rng.dirichlet([1,1,1], k)
        S = np.stack([a, b, lam[:,0], lam[:,1]], 1)
        r = run(S, n)
        inD = r[:,0] >= 0; nd += int(inD.sum())
        for c in np.unique(r[inD,0]): tot[int(c)] = tot.get(int(c), 0) + int((r[inD,0] == c).sum())
        bad = np.where(inD & ((r[:,0] != 4) | (r[:,1] != 1)))[0]
        for i in bad[:5000]: hits.append((*S[i], *r[i]))
        print(chunk + k, "in D*:", nd, tot, "anomalies:", len(hits), round(time.time()-t0), flush=True)
    np.save(f"targeted_hits_{seed}.npy", np.array(hits))
