"""Independent cross-check (referee).  Explicit triangle vertices, mpmath, finite differences / ODE flow.
Compares with proof/local2.quantities2 evaluated in mpmath."""
import sys, random
sys.path.insert(0, '../proof')
from mpmath import mp, mpf, mpc, sqrt, cos, sin, pi, arg, re, im, fabs, exp
from local2 import quantities2
mp.dps = 50
class NM: sqrt = staticmethod(mp.sqrt); zero = mpf(0); one = mpf(1)
cross = lambda a, b: re(a)*im(b) - im(a)*re(b)
dot = lambda a, b: re(a)*re(b) + im(a)*im(b)

def setup(g1, g2, beta):
    phi = [mpf(0), g1, g1+g2]; u = [mpc(cos(p), sin(p)) for p in phi]
    e = [z*z for z in u]; mu = mpc(cos(beta), sin(beta))/3
    A = cross(e[1]-e[0], e[2]-e[0])
    lam = [cross(e[1]-mu, e[2]-mu)/A, cross(e[2]-mu, e[0]-mu)/A, cross(e[0]-mu, e[1]-mu)/A]
    s = [cross(u[1], u[2]), cross(u[2], u[0]), cross(u[0], u[1])]
    return u, lam, s, mu

class Tri:
    def __init__(self, P): self.P = P; self.A = cross(P[1]-P[0], P[2]-P[0])
    def lam(self, x):
        P = self.P; return [cross(P[(i+1) % 3]-x, P[(i+2) % 3]-x)/self.A for i in range(3)]
    def m(self, x):
        l = self.lam(x); tot = mpc(0)
        for i in range(3):
            d = x - self.P[i]; tot += l[i]*(d/abs(d))**2
        return tot
    def G(self, x): return abs(self.m(x))**2 - mpf(1)/9
    def grad(self, x, h=mpf(10)**-16):
        return mpc((self.G(x+h)-self.G(x-h))/(2*h), (self.G(x+1j*h)-self.G(x-1j*h))/(2*h))
    def tau(self, x): return 1j*self.grad(x)
    def ka(self, x): m = self.m(x); return mpc(-im(m), re(m)+abs(m))
    def kb(self, x): m = self.m(x); return mpc(abs(m)-re(m), -im(m))
    def Phi(self, x):
        l = self.lam(x); return [l[i]*abs(x-self.P[i])**3 for i in range(3)]
    def L(self, x, kfun):
        k = kfun(x); return [dot(k, x-self.P[i])/abs(x-self.P[i])**3 for i in range(3)]
    def flow(self, x, h):          # one RK4 step of x' = tau(x)
        f = self.tau; k1 = f(x); k2 = f(x+h/2*k1); k3 = f(x+h/2*k2); k4 = f(x+h*k3)
        return x + h/6*(k1+2*k2+2*k3+k4)

def det3(a, b, c):
    return a[0]*(b[1]*c[2]-b[2]*c[1]) - a[1]*(b[0]*c[2]-b[2]*c[0]) + a[2]*(b[0]*c[1]-b[1]*c[0])
def cr3(a, b): return [a[1]*b[2]-a[2]*b[1], a[2]*b[0]-a[0]*b[2], a[0]*b[1]-a[1]*b[0]]
def rel(a, b): return float(abs(a-b)/(abs(a)+abs(b)+mpf(10)**-40))

def check(g1, g2, beta, verbose=False):
    u, lam, s, mu = setup(g1, g2, beta)
    if min(lam) <= 0 or min(s) <= 0: return None
    N = sum(lam[i]*s[(i+1) % 3]*s[(i+2) % 3] for i in range(3))
    # explicit triangle: r_i = s_i/lam_i (definition, Section 4), then rescaled so that 1/r_i = lam_i s_j s_k/N
    r = [s[i]/lam[i] for i in range(3)]
    sigma = s[0]*s[1]*s[2]/N
    r = [ri/sigma for ri in r]; kap = [1/ri for ri in r]
    T = Tri([-r[i]*u[i] for i in range(3)])
    x0 = mpc(0)
    errs = {}
    errs['lam0'] = max(rel(a, b) for a, b in zip(T.lam(x0), lam)); errs['m0'] = rel(T.m(x0), mu)
    # A3: affine expansion of lambda, and d_i/r_i
    v = mpc(random.uniform(-1, 1), random.uniform(-1, 1))*mpf('0.3')
    lv = T.lam(v); e3 = 0
    for i in range(3):
        j, k = (i+1) % 3, (i+2) % 3
        om = (lam[k]*s[j]*u[j] - lam[j]*s[k]*u[k])/N
        e3 = max(e3, float(abs(lv[i] - lam[i]*(1+cross(om, v)))), float(abs((v-T.P[i])*kap[i] - (u[i]+kap[i]*v))))
    errs['A3'] = e3
    Q = quantities2([re(z) for z in u], [im(z) for z in u], (re(mu), im(mu)), NM)
    g = T.grad(x0); tau = 1j*g
    errs['gradG2'] = rel(abs(g)**2, Q['gradG2'])
    h = mpf(10)**-13
    out = dict(gradG=float(abs(g)), N=float(N))
    for name, kf in (('a', T.ka), ('b', T.kb)):
        R = Q[name]
        if R['knorm2'] < mpf('0.01'): continue
        qf = lambda x: cross(kf(x), T.tau(x))
        q0 = qf(x0); dq = (qf(x0+h*tau)-qf(x0-h*tau))/(2*h)
        kt = dot(kf(x0), tau)
        errs['q_'+name] = float(abs(q0-R['q'])/abs(kf(x0))/abs(tau)); errs['dq_'+name] = float(abs(dq-R['dq'])/(abs(dq)+abs(q0)+mpf(10)**-30))
        errs['kt_'+name] = rel(kt, R['kt'])
        # chat from explicit L_i = (k.u_i)/r_i^2
        L0 = T.L(x0, kf); Lp = T.L(x0+h*tau, kf); Lm = T.L(x0-h*tau, kf); L1 = [(a-b)/(2*h) for a, b in zip(Lp, Lm)]
        LxL = cr3(L0, L1); zeta = T.Phi(x0)
        cs = [LxL[i]/zeta[i] for i in range(3)]
        errs['c_consistent_'+name] = max(rel(cs[0], cs[1]), rel(cs[0], cs[2]))
        c = cs[0]
        chat_mine = sum(s[i]**5*lam[(i+1) % 3]**4*lam[(i+2) % 3]**4*LxL[i]/(kap[(i+1) % 3]*kap[(i+2) % 3])**2 for i in range(3))
        errs['chat_'+name] = rel(chat_mine, R['chat'])
        factor = N**7/(s[0]*s[1]*s[2])**5*sum(s[i]**6*(lam[(i+1) % 3]*lam[(i+2) % 3]/lam[i])**2 for i in range(3))
        errs['chat=c*factor_'+name] = rel(c*factor, R['chat'])
        # geometric inflection test on the caustic itself: zeta(s) = Phi(x(s)), x' = tau(x) on Sigma
        hh = mpf(10)**-7
        xp = T.flow(x0, hh); xm = T.flow(x0, -hh)
        errs['driftG'] = float(max(abs(T.G(xp)), abs(T.G(xm))))
        zp, zm = T.Phi(xp), T.Phi(xm)
        z1 = [(a-b)/(2*hh) for a, b in zip(zp, zm)]; z2 = [(a-2*b+cc)/hh**2 for a, b, cc in zip(zp, zeta, zm)]
        dz = det3(zeta, z1, z2)
        LxZ = cr3(L0, zeta); bet = sum(a*b for a, b in zip(z1, LxZ))/sum(a*a for a in LxZ)
        z2n = sum(a*a for a in zeta)
        errs['tangent_L.z1_'+name] = float(abs(sum(a*b for a, b in zip(L0, z1)))/(sqrt(sum(a*a for a in L0))*sqrt(sum(a*a for a in z1))+mpf(10)**-40))
        pred = bet**2*z2n**2*c
        errs['det(z,z1,z2)=beta^2|z|^4 c_'+name] = float(abs(dz-pred)/(abs(dz)+abs(pred)+mpf(10)**-60))
        out['sign_det_'+name] = int(mp.sign(dz)); out['sign_chat_'+name] = int(mp.sign(R['chat']))
        kn = sqrt(R['knorm2']); tn = abs(tau)
        out['chat_n_'+name] = float(R['chat']/(kn*kn*tn)); out['q_n_'+name] = float(R['q']/(kn*tn)); out['P_n_'+name] = float(R['dq']*R['kt']/(kn**2*tn**3))
        # independent angle derivative: theta = arg(tau) - arg(kernel eigvector of 3M-I), M from scratch
        def theta(x):
            l = T.lam(x); Mxx = Mxy = Myy = mpf(0)
            for i in range(3):
                d = (x-T.P[i]); d = d/abs(d); Mxx += l[i]*re(d)**2; Mxy += l[i]*re(d)*im(d); Myy += l[i]*im(d)**2
            # eigenvector for the smaller eigenvalue
            tr = Mxx+Myy; dd = sqrt((Mxx-Myy)**2/4 + Mxy**2); ev = tr/2 - dd
            w = mpc(Mxy, ev-Mxx) if abs(Mxy)+abs(ev-Mxx) > abs(ev-Myy)+abs(Mxy)*0 and abs(mpc(Mxy, ev-Mxx)) > abs(mpc(ev-Myy, Mxy)) else mpc(ev-Myy, Mxy)
            return arg(T.tau(x)) - arg(w), ev
        t0, ev0 = theta(x0); tp, _ = theta(x0+h*tau); tm, _ = theta(x0-h*tau)
        errs['eig=1/3'] = float(abs(ev0-mpf(1)/3))
        def wrap(a):
            a = a - pi*mp.nint(a/pi); return a
        dth = wrap(tp-tm)/(2*h)
        # verifier-style: sin(theta) = q/(|k||tau|); theta' sign at q=0 equals sign of P.  Compare d(theta) with (dq*kt - q*dkt)/(|k|^2|tau|^2)
        ktf = lambda x: dot(kf(x), T.tau(x)); dkt = (ktf(x0+h*tau)-ktf(x0-h*tau))/(2*h)
        dth2 = (R['dq']*R['kt'] - R['q']*dkt)/(R['knorm2']*tn**2)
        errs['dtheta_'+name] = float(abs(dth-dth2)/(abs(dth)+abs(dth2)+mpf(10)**-30))
        errs['sin(theta)_'+name] = float(abs(abs(sin(t0)) - abs(R['q'])/(kn*tn)))
        out['dtheta_n'] = float(dth/tn)
    return errs, out

if __name__ == '__main__':
    random.seed(int(sys.argv[1]) if len(sys.argv) > 1 else 1)
    npts = int(sys.argv[2]) if len(sys.argv) > 2 else 200
    worst = {}; res = []; n = 0; modes = ['generic', 'flat', 'veryflat', 'g3pi', 'edge']
    while n < npts:
        mode = modes[n % len(modes)]
        g1 = mpf(random.uniform(0.05, 3.1)); g2 = mpf(random.uniform(0.05, 3.1)); beta = mpf(random.uniform(0, 6.2831853))
        if mode in ('flat', 'veryflat', 'g3pi'):
            # chart-1 style sampling (own derivation): e12 on chord e1 e2, ray through mu hits circle at e3
            g1 = pi - mpf(10)**(-random.uniform(1, 4) if mode == 'flat' else -random.uniform(4, 12)) if mode != 'g3pi' else mpf(random.uniform(2.0, 3.1))
            a = mpf(random.random())
            if mode == 'g3pi': a = mpf(10)**(-random.uniform(1, 6))
            e2 = exp(2j*g1); b = a + (1-a)*e2; mu = exp(1j*beta)/3; dd = mu - b
            qa = abs(dd)**2; qb = dot(b, dd); qc = abs(b)**2 - 1
            t = (sqrt(qb*qb-qa*qc)-qb)/qa; e3 = b + t*dd
            psi = arg(e3)
            if psi < 0: psi += 2*pi
            g2 = psi/2 + pi - g1
        if mode == 'edge':   # push mu towards an edge of the e-triangle: some lambda tiny
            st = setup(g1, g2, beta)
            if min(st[1]) <= 0: continue
            lo, hi = beta, beta
            d = mpf('0.01'); b = beta
            while min(setup(g1, g2, b+d)[1]) > 0 and b < beta+7: b += d
            if b >= beta+7: continue
            lo, hi = b, b+d
            for _ in range(60):
                mid = (lo+hi)/2
                if min(setup(g1, g2, mid)[1]) > 0: lo = mid
                else: hi = mid
            beta = lo - mpf(10)**(-random.uniform(2, 9))
        r = check(g1, g2, beta)
        if r is None: continue
        errs, out = r; n += 1; out['mode'] = mode; out['pt'] = (float(g1), float(g2), float(beta)); res.append(out)
        for k, v in errs.items():
            if v > worst.get(k, (0, None))[0] or k not in worst: worst[k] = (v, (mode, float(g1), float(g2), float(beta)))
    print("points:", n)
    for k in sorted(worst): print("  max err %-36s %.3e  at %s" % (k, worst[k][0], worst[k][1]))
    import collections
    cnt = collections.Counter()
    for o in res:
        for nm in 'ab':
            if 'sign_det_'+nm in o: cnt[('det', o['sign_det_'+nm], 'chat', o['sign_chat_'+nm])] += 1
    print("sign table (det(zeta,zeta',zeta''), chat):", dict(cnt))
    gg = [o['gradG'] for o in res]; print("|grad G| range %.4f %.4f" % (min(gg), max(gg)), " N min %.4f" % min(o['N'] for o in res))
    ch = [o[k] for o in res for k in ('chat_n_a', 'chat_n_b') if k in o]; print("chat normalised range %.3e %.3e" % (min(ch), max(ch)))
    # near q = 0: P
    nq = [(abs(o['q_n_'+nm]), o['P_n_'+nm], o['dtheta_n'], o['pt']) for o in res for nm in 'ab' if 'q_n_'+nm in o]
    nq.sort(); print("smallest |q| samples (|q|, P_n, dtheta_n):"); [print("   %.3e %.4f %.4f %s" % t) for t in nq[:8]]
    print("min over samples of max(|q_n|, P_n) :", min(max(a, b) for a, b, _, _ in nq))
