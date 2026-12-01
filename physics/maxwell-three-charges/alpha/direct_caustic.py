"""Direct check: trace the fold curve |m| = t in a fixed triangle (polar bisection about the minimiser of |m|),
map by Phi_alpha into the chart sum zeta = 1, count cusps and inflections (sign changes of det(z, z', z'') away from cusps),
and test the image polyline for self-intersections."""
import numpy as np, sys
def mfun(X, Y, a, b):
    l3 = Y/b; l2 = X-l3*a; l1 = 1-l2-l3; P = [(0, 0), (1, 0), (a, b)]; lam = [l1, l2, l3]
    mr = mi = 0; r = []
    for (px, py), l in zip(P, lam):
        dx = X-px; dy = Y-py; rr = dx*dx+dy*dy; mr = mr + l*(dx*dx-dy*dy)/rr; mi = mi + l*2*dx*dy/rr; r.append(np.sqrt(rr))
    return mr, mi, lam, r
def study(a, b, alpha, N=6000):
    t = alpha/(alpha+1)
    xs = np.linspace(min(0, a), max(1, a), 600); ys = np.linspace(0, b, 600); X, Y = np.meshgrid(xs, ys)
    with np.errstate(all='ignore'):
        mr, mi, lam, r = mfun(X, Y, a, b)
    ins = (lam[0] > 0) & (lam[1] > 0) & (lam[2] > 0); A = np.where(ins, mr*mr+mi*mi, 9)
    if A.min() >= t*t: return None
    i = np.unravel_index(np.argmin(A), A.shape); c = np.array([X[i], Y[i]])
    th = np.linspace(0, 2*np.pi, N, endpoint=False); dx, dy = np.cos(th), np.sin(th)
    def val(tt):
        with np.errstate(all='ignore'):
            mr, mi, lam, r = mfun(c[0]+tt*dx, c[1]+tt*dy, a, b)
        ins = (lam[0] > 0) & (lam[1] > 0) & (lam[2] > 0)
        return np.where(ins, mr*mr+mi*mi, 9) - t*t
    lo = np.zeros(N); hi = np.zeros(N); found = np.zeros(N, bool); prev = np.zeros(N); multi = 0
    for tt in np.linspace(0, 2.5, 2500)[1:]:
        v = val(np.full(N, tt)); ex = (~found) & (v >= 0); hi[ex] = tt; lo[ex] = prev[ex]; found |= ex
        multi += int((found & (v < 0)).sum()); prev = np.where(found, prev, tt)
    for _ in range(60):
        mid = 0.5*(lo+hi); v = val(mid); lo = np.where(v < 0, mid, lo); hi = np.where(v < 0, hi, mid)
    tt = 0.5*(lo+hi); x = c[0]+tt*dx; y = c[1]+tt*dy
    mr, mi, lam, r = mfun(x, y, a, b)
    z = np.stack([lam[i]*r[i]**(2*alpha+2) for i in range(3)], 1); z /= z.sum(1)[:, None]
    z1 = (np.roll(z, -1, 0)-np.roll(z, 1, 0))/2; z2 = np.roll(z, -1, 0)-2*z+np.roll(z, 1, 0)
    C = np.cross(z, z1); W = np.einsum('ij,ij->i', C, z2)
    rev = (C*np.roll(C, -1, 0)).sum(1) < 0; cus = np.where(rev)[0]
    mask = np.ones(N, bool)
    for i in cus:
        for k in range(-8, 10): mask[(i+k) % N] = False
    idx = np.where(mask)[0]; s = np.sign(W[idx]); infl = int((s*np.roll(s, -1) < 0).sum())
    # self-intersection test on a decimated polyline in the chart (z1, z2)
    w = z[::6, :2]; n = len(w); p1 = w; p2 = np.roll(w, -1, 0)
    def ccw(A, B, C): return (C[...,1]-A[...,1])*(B[...,0]-A[...,0]) - (B[...,1]-A[...,1])*(C[...,0]-A[...,0])
    A_, B_ = p1[:, None, :], p2[:, None, :]; C_, D_ = p1[None, :, :], p2[None, :, :]
    inter = (ccw(A_, C_, D_)*ccw(B_, C_, D_) < 0) & (ccw(A_, B_, C_)*ccw(A_, B_, D_) < 0)
    ii, jj = np.where(inter); far = (np.abs(ii-jj) > 2) & (np.abs(ii-jj) < n-2)
    return len(cus), infl, int(far.sum()//2), multi
rng = np.random.default_rng(1)
shapes = [(0.5, 0.866), (0.3, 0.5), (0.45, 0.2), (0.1, 0.3), (0.2, 0.9), (0.4, 0.08)] + [(rng.uniform(0, 0.5), 0) for _ in range(6)]
shapes = [(a, b if b else np.sqrt(1-(1-a)**2)*np.exp(rng.uniform(np.log(0.05), 0))) for a, b in shapes]
for alpha in [0.3, 0.5, 0.75, 1.0, 2.0, 5.0]:
    res = [study(a, b, alpha) for a, b in shapes]
    print("alpha %.2f  (cusps, inflections, self-intersections, non-star flags):" % alpha, [r[:3] if r else None for r in res], flush=True)
