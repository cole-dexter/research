"""Numerical count of equilibria of V = sum_i zeta_i * rho_i^(-alpha), rho_i = |x - p_i|^2,
for three positive charges at p1=(0,0), p2=(1,0), p3=(a,b).  Coulomb potential is alpha = 1/2.
All equilibria lie in the open triangle.  Non-rigorous exploration (multi-start Newton)."""
import numpy as np, numba as nb, sys, time

@nb.njit(cache=True)
def grad_hess(x, y, a, b, z1, z2, z3, al):
    px = (0.0, 1.0, a); py = (0.0, 0.0, b); z = (z1, z2, z3)
    gx = gy = hxx = hxy = hyy = 0.0
    for i in range(3):
        dx = x - px[i]; dy = y - py[i]
        r = dx*dx + dy*dy
        w = z[i] * r**(-al-1.0)          # gradient of rho^-al is -2 al rho^(-al-1) d ; drop the factor -2 al
        gx += w*dx; gy += w*dy
        w2 = -2.0*(al+1.0) * z[i] * r**(-al-2.0)
        hxx += w + w2*dx*dx; hyy += w + w2*dy*dy; hxy += w2*dx*dy
    return gx, gy, hxx, hxy, hyy

@nb.njit(cache=True)
def equilibria(a, b, z1, z2, z3, al, n, out):
    """multi-start Newton from a barycentric grid; returns number found, fills out[k] = (x,y,det,|g|)"""
    cnt = 0
    px = (0.0, 1.0, a); py = (0.0, 0.0, b)
    nring = 14; nang = 5
    ngrid = (n-1)*(n-2)//2
    nstart = ngrid + 3*nring*nang
    i = 1; j = 0
    for sidx in range(nstart):
        if sidx < ngrid:
            j += 1
            if j >= n - i:
                i += 1; j = 1
            u = i / n; v = j / n
            x = v + u*a; y = u*b
        else:
            q = sidx - ngrid
            vtx = q // (nring*nang); rr = (q // nang) % nring; aa = q % nang
            k1 = (vtx+1) % 3; k2 = (vtx+2) % 3
            e1x = px[k1]-px[vtx]; e1y = py[k1]-py[vtx]; e2x = px[k2]-px[vtx]; e2y = py[k2]-py[vtx]
            w = (aa + 0.5)/nang
            dx = (1-w)*e1x + w*e2x; dy = (1-w)*e1y + w*e2y
            fac = 0.5 * 10.0**(-0.45*rr)
            x = px[vtx] + fac*dx; y = py[vtx] + fac*dy
        ok = False
        for it in range(200):
            gx, gy, hxx, hxy, hyy = grad_hess(x, y, a, b, z1, z2, z3, al)
            det = hxx*hyy - hxy*hxy
            if det == 0.0: break
            sx = (hyy*gx - hxy*gy)/det; sy = (hxx*gy - hxy*gx)/det
            st = np.sqrt(sx*sx + sy*sy)
            dmin = 1e300
            for c in range(3):
                d = np.sqrt((x-px[c])**2 + (y-py[c])**2)
                if d < dmin: dmin = d
            lim = 0.3*dmin
            if st > lim:
                sx *= lim/st; sy *= lim/st
            x -= sx; y -= sy
            if not (np.isfinite(x) and np.isfinite(y)): break
            if st < 1e-12*dmin:
                ok = True; break
        if not ok: continue
        uu = y / b; vv = x - uu*a
        if uu <= 0 or vv <= 0 or uu + vv >= 1: continue
        dmin = 1e300
        for c in range(3):
            d = np.sqrt((x-px[c])**2 + (y-py[c])**2)
            if d < dmin: dmin = d
        dup = False
        for k in range(cnt):
            if (out[k,0]-x)**2 + (out[k,1]-y)**2 < 1e-12*dmin*dmin: dup = True; break
        if dup: continue
        gx, gy, hxx, hxy, hyy = grad_hess(x, y, a, b, z1, z2, z3, al)
        if cnt < out.shape[0]:
            out[cnt,0] = x; out[cnt,1] = y; out[cnt,2] = hxx*hyy - hxy*hxy; out[cnt,3] = np.sqrt(gx*gx+gy*gy)
        cnt += 1
    return cnt

@nb.njit(parallel=True, cache=True)
def survey(P, al, n):
    m = P.shape[0]
    res = np.zeros((m, 3), np.int64)   # count, minima (det>0 means extremum of V in plane), saddles
    for t in nb.prange(m):
        out = np.zeros((16, 4))
        c = equilibria(P[t,0], P[t,1], P[t,2], P[t,3], 1.0, al[t], n, out)
        mi = 0; sa = 0
        for k in range(min(c, 16)):
            if out[k,2] > 0: mi += 1
            else: sa += 1
        res[t,0] = c; res[t,1] = mi; res[t,2] = sa
    return res

def sample(m, rng, alpha=None):
    # triangle: p3 = (a,b) with b>0; cover flat and tall shapes; charges log-uniform over 10^-3..10^3
    a = rng.uniform(-1.5, 2.5, m); b = np.exp(rng.uniform(np.log(1e-2), np.log(4.0), m))
    z1 = 10**rng.uniform(-3, 3, m); z2 = 10**rng.uniform(-3, 3, m)
    P = np.stack([a, b, z1, z2], 1)
    al = np.full(m, alpha) if alpha is not None else 10**rng.uniform(-1.5, 1.5, m)
    return P, al

if __name__ == "__main__":
    m = int(float(sys.argv[1])); alpha = None if sys.argv[2] == "scan" else float(sys.argv[2])
    seed = int(sys.argv[3]) if len(sys.argv) > 3 else 0; n = int(sys.argv[4]) if len(sys.argv) > 4 else 24
    rng = np.random.default_rng(seed); t0 = time.time(); tot = {}
    hits = []
    for chunk in range(0, m, 200000):
        P, al = sample(min(200000, m - chunk), rng, alpha)
        r = survey(P, al, n)
        for c in np.unique(r[:,0]): tot[int(c)] = tot.get(int(c), 0) + int((r[:,0] == c).sum())
        bad = np.where((r[:,0] >= 5) | (r[:,0] % 2 == 1) | (r[:,2] - r[:,1] != 2))[0]
        for i in bad[:2000]: hits.append((*P[i], al[i], *r[i]))
        print(chunk, tot, len(hits), round(time.time()-t0), flush=True)
    np.save(f"hits_{sys.argv[2]}_{seed}.npy", np.array(hits))
