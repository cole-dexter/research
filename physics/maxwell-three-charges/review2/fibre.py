"""Referee: whole fold curve for explicit triangles (float64).  Direct caustic (cusps, curvature sign in the chart
sum zeta = 1) versus the verifier's q, P, chat evaluated through proof/local2.py at the same points."""
import sys, math
sys.path.insert(0, '../proof')
import numpy as np
from local2 import quantities2
class NM: sqrt = staticmethod(np.sqrt); zero = 0.0; one = 1.0
def run(P, n=6000, label=""):
    P = np.array(P, float)
    A = (P[1, 0]-P[0, 0])*(P[2, 1]-P[0, 1]) - (P[1, 1]-P[0, 1])*(P[2, 0]-P[0, 0]); assert A > 0
    def geom(x, y):
        lam = []; d = []
        for i in range(3):
            j, k = (i+1) % 3, (i+2) % 3
            lam.append(((P[j, 0]-x)*(P[k, 1]-y) - (P[j, 1]-y)*(P[k, 0]-x))/A); d.append((x-P[i, 0], y-P[i, 1]))
        r = [np.hypot(*dd) for dd in d]
        mr = sum(lam[i]*(d[i][0]**2-d[i][1]**2)/r[i]**2 for i in range(3)); mi = sum(lam[i]*2*d[i][0]*d[i][1]/r[i]**2 for i in range(3))
        return lam, d, r, mr, mi
    def G(x, y): g = geom(x, y); return g[3]**2+g[4]**2-1/9
    # centre: argmin of G on a barycentric grid
    best = None
    for a in np.linspace(0.01, 0.98, 120):
        for b in np.linspace(0.01, 0.99-a, 120):
            x, y = a*P[0]+b*P[1]+(1-a-b)*P[2]; g = G(x, y)
            if best is None or g < best[0]: best = (g, x, y)
    g0, cx, cy = best
    if g0 >= 0: print(label, "no minimum region found (G >= 0 on grid)"); return
    th = np.linspace(0, 2*np.pi, n, endpoint=False); c, s = np.cos(th), np.sin(th)
    # outward march to first sign change, then bisection
    lo = np.zeros(n); hi = np.zeros(n); step = 1e-3*np.sqrt(A); found = np.zeros(n, bool); rr = np.zeros(n)
    for it in range(4000):
        rr2 = rr+step
        with np.errstate(all='ignore'): g = G(cx+rr2*c, cy+rr2*s)
        new = (~found) & (g > 0); lo[new] = rr[new]; hi[new] = rr2[new]; found |= new; rr = np.where(found, rr, rr2)
        if found.all(): break
    assert found.all()
    for _ in range(60):
        mid = (lo+hi)/2; g = G(cx+mid*c, cy+mid*s); neg = g < 0; lo = np.where(neg, mid, lo); hi = np.where(neg, hi, mid)
    R = (lo+hi)/2; x, y = cx+R*c, cy+R*s
    lam, d, r, mr, mi = geom(x, y)
    zeta = np.array([lam[i]*r[i]**3 for i in range(3)]); z = zeta/zeta.sum(0)
    gam = z[:2]
    def dper(f): return (np.roll(f, -1, axis=-1)-np.roll(f, 1, axis=-1))/(2*(th[1]-th[0]))
    g1_ = dper(gam); g2_ = dper(g1_)
    speed = np.hypot(*g1_); curv = g1_[0]*g2_[1]-g1_[1]*g2_[0]
    flips = np.where((g1_*np.roll(g1_, -1, axis=1)).sum(0) < 0)[0]
    # verifier quantities at the same points
    cu = [d[i][0]/r[i] for i in range(3)]; su = [d[i][1]/r[i] for i in range(3)]
    Q = quantities2(cu, su, (mr, mi), NM)
    use_a = Q['a']['knorm2'] >= Q['b']['knorm2']; pick = lambda key: np.where(use_a, Q['a'][key], Q['b'][key])
    kn = np.sqrt(pick('knorm2')); tn = np.sqrt(Q['gradG2'])
    q = pick('q')/(kn*tn); Pn = pick('dq')*pick('kt')/(kn**2*tn**3); ch = pick('chat')/(kn**2*tn)
    # zeros of q: sign changes of q with the line-field sign fixed -> use sin(2 theta) proxy: q*kt
    qq = q*pick('kt')/(kn*tn)           # = sin(theta) cos(theta): changes sign at theta = multiples of pi/2
    zc = [i for i in np.where(qq*np.roll(qq, -1) < 0)[0] if abs(q[i]) < 0.5]     # those where sin(theta) ~ 0
    away = speed > 0.05*speed.max()
    print("%s: lam range on Sigma [%.3g, %.3g]; direct cusps (tangent flips) at theta=%s; verifier q-zeros at theta=%s" % (label, min(l.min() for l in lam), max(l.max() for l in lam), np.round(th[flips], 3), np.round(th[zc], 3)))
    print("   P_n at q-zeros: %s ; min over curve of max(|q|,P_n): %.3f ; chat_n range [%.3e, %.3e]; direct curvature sign away from cusps: #neg %d #pos %d ; |gradG| min %.3f" % (np.round(Pn[zc], 3), np.maximum(np.abs(q), Pn).min(), ch.min(), ch.max(), (curv[away] < 0).sum(), (curv[away] > 0).sum(), tn.min()))
    # rotation of tangent line of the caustic: n = (L1-L3, L2-L3)
run([(0, 0), (1, 0), (0.5, math.sqrt(3)/2)], label="equilateral")
run([(0, 0), (1, 0), (0.3, 0.7)], label="scalene")
run([(0, 0), (1, 0), (0.9, 0.25)], label="obtuse")
run([(0, 0), (1, 0), (0.45, 0.05)], label="flat h=.05")
run([(0, 0), (1, 0), (0.2, 0.012)], label="flat h=.012", n=8000)
run([(0, 0), (0.03, 0), (0.4, 1.0)], label="needle")
run([(0, 0), (1, 0), (1.6, 0.2)], label="obtuse wide")
