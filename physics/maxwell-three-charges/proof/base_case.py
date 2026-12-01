"""Base case: rigorous winding numbers along the fold curve Sigma of the equilateral triangle.
Certifies (ball arithmetic, python-flint/Arb):
  Delta arg(tau) = 2 pi * w_tau,  Delta arg(k) = pi * w_k,  Delta arg(n) = pi * w_n
where tau = rot90(grad G), k = kernel direction (line field), n = normal of the tangent line of the
caustic in the affine chart zeta_1 + zeta_2 + zeta_3 = 1, i.e. n = (L_1 - L_3, L_2 - L_3) (line field).
Expected: w_tau = 1, w_k = -1 (so |Delta angle(k, tau)| = 3 pi: three cusps), |w_n| = 1.
Method: Sigma is covered by sector boxes {theta in [t_j, t_{j+1}], rho in [r-, r+]} about the centroid
on which G(r-) < 0 < G(r+) and dG/drho > 0, so Sigma is a graph over each sector; on each box the three
vector fields are enclosed in cones of half-angle < 45 degrees."""
import sys, math
from flint import arb, ctx
from jets import Jet, X, Y
ctx.prec = 80
PX = [arb(0), arb(1), arb(1)/2]; PY = [arb(0), arb(0), arb(3).sqrt()/2]
CX = arb(1)/2; CY = arb(3).sqrt()/6
T2 = (PX[1]-PX[0])*(PY[2]-PY[0]) - (PY[1]-PY[0])*(PX[2]-PX[0])
def fields(xb, yb):
    x = X(arb(0), arb(1)) + xb; y = Y(arb(0), arb(1)) + yb
    def bary(j, k): return ((PX[j]-x)*(PY[k]-y) - (PY[j]-y)*(PX[k]-x))/T2
    lam = [bary(1, 2), bary(2, 0), bary(0, 1)]
    d = [(x-PX[i], y-PY[i]) for i in range(3)]; rho = [a*a+b*b for a, b in d]
    mr = Jet(arb(0)); mi = Jet(arb(0))
    for i in range(3):
        mr = mr + lam[i]*(d[i][0]*d[i][0]-d[i][1]*d[i][1])/rho[i]; mi = mi + lam[i]*(2*d[i][0]*d[i][1])/rho[i]
    G = mr*mr + mi*mi - arb(1)/9
    absm = (mr.c[0]*mr.c[0] + mi.c[0]*mi.c[0]).sqrt()
    ks = [(-mi.c[0], mr.c[0]+absm), (absm-mr.c[0], -mi.c[0])]
    return G, d, rho, ks
def cone(v):
    """v = (X, Y) balls.  Returns midpoint direction if the enclosure lies within 45 degrees of it, else None."""
    mx, my = float(v[0].mid()), float(v[1].mid()); nrm = math.hypot(mx, my)
    if nrm == 0: return None
    ux, uy = mx/nrm, my/nrm
    dot = v[0]*arb(ux) + v[1]*arb(uy); crs = v[0]*arb(uy) - v[1]*arb(ux)
    if dot > 0 and (dot - abs(crs)) > 0: return (ux, uy)
    return None
def sector(t0, t1):
    th = arb((t0+t1)/2, (t1-t0)/2); c, s = th.cos(), th.sin()
    # float root on the mid ray
    tm = (t0+t1)/2; cm, sm = arb(tm).cos(), arb(tm).sin()
    lo, hi = 0.0, 0.25
    for _ in range(60):
        r = (lo+hi)/2; g = fields(CX + r*cm, CY + r*sm)[0].c[0]
        if g < 0: lo = r
        else: hi = r
    r0 = (lo+hi)/2; dl = 6*(t1-t0)*0.2 + 1e-9
    def Gat(r): return fields(CX + arb(r)*c, CY + arb(r)*s)[0].c[0]
    if not (Gat(r0-dl) < 0 and Gat(r0+dl) > 0): return None
    rb = arb(r0, dl)
    G, d, rho, ks = fields(CX + rb*c, CY + rb*s)
    Gx, Gy = G.c[1], G.c[2]
    if not (Gx*c + Gy*s > 0): return None
    tau = (-Gy, Gx); ct = cone(tau)
    if ct is None: return None
    for k in ks:
        ck = cone(k)
        if ck is None: continue
        L = [(k[0]*d[i][0].c[0] + k[1]*d[i][1].c[0])/(rho[i].c[0]*rho[i].c[0].sqrt()) for i in range(3)]
        n = (L[0]-L[2], L[1]-L[2]); cn = cone(n)
        if cn is None: continue
        return (r0-dl, r0+dl), ct, ck, cn
    return None
def main(M):
    pieces = []; stack = [(2*math.pi*j/M, 2*math.pi*(j+1)/M) for j in range(M)][::-1]
    while stack:
        t0, t1 = stack.pop()
        r = sector(t0, t1)
        if r is None:
            if t1 - t0 < 1e-7: print("FAILED at theta", t0, t1); return
            tm = (t0+t1)/2; stack.append((tm, t1)); stack.append((t0, tm)); continue
        pieces.append((t0, t1) + r)
    pieces.sort()
    # consecutive rho-intervals must overlap (same branch of Sigma)
    for a, b in zip(pieces, pieces[1:] + pieces[:1]):
        if not (max(a[2][0], b[2][0]) < min(a[2][1], b[2][1])): print("rho intervals do not overlap at", a[1]); return
    def wind(idx, linefield):
        tot = 0.0; prev = pieces[0][idx]; first = prev
        for p in pieces[1:] + [pieces[0]]:
            cur = p[idx]
            if linefield and prev[0]*cur[0] + prev[1]*cur[1] < 0: cur = (-cur[0], -cur[1])
            dot = prev[0]*cur[0] + prev[1]*cur[1]; crs = prev[0]*cur[1] - prev[1]*cur[0]
            assert dot > 0, "consecutive cone axes more than 90 degrees apart"
            tot += math.atan2(crs, dot); prev = cur
        return tot/math.pi
    wt, wk, wn = wind(3, False), wind(4, True), wind(5, True)
    print("sector boxes:", len(pieces))
    print("Delta arg(tau)/pi = %.6f   Delta arg(k)/pi = %.6f   Delta arg(n)/pi = %.6f" % (wt, wk, wn))
    print("=> cusps = |Delta(arg tau - arg k)|/pi = %.6f ; total rotation of caustic tangent line = %.6f pi" % (abs(wt-wk), abs(wn)))
if __name__ == "__main__":
    main(int(sys.argv[1]) if len(sys.argv) > 1 else 720)
