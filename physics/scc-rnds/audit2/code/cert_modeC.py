"""(b) mode C half-paths: y < 89/250; left cells down to y = 0.36*0.94^49, right to 0.36*0.94^29.
theta = 0 on |s|<=sd (real axis), smoothstep to th_inf on [sd, sb], then constant; g = 0.
Criterion (i):  A + h0 min(B1,0) + h0^2 min(C,0) > 0  for E in cell, gamma in [0,a0].
Path parameters (sd, ramp, th_inf, rho_t) are read as DATA from the paper's record file
(they only select a path); every inequality is re-verified by this code.
usage: cert_modeC.py L|R [k0 k1]
"""
import sys, json, time
from core import *

SUPP = '/home/user/research/physics/scc-rnds/research/src/zenodo-24285821/supp/rnds-scc-supplement/certificates/'
t0 = time.time()


def load_params(side):
    out = []
    for line in open(SUPP + 'cert_modeC_cells_L110.jsonl'):
        d = json.loads(line)
        if d['side'] == side:
            out.append((d['params']['sd'], d['params']['ramp'], d['params']['th_inf'], d['rho_t']))
    return out


class HalfPath:
    def __init__(self, side, sd, ramp, th_inf, rho_t):
        self.side = side
        self.sgn = -1 if side == 'L' else 1
        self.hc = RP if side == 'L' else RC
        self.Drad = Q_(1, 20) if side == 'L' else Q_(1)
        self.sd, self.sb = sd, sd + ramp        # exact double breakpoints
        self.th_inf_f, self.rho_t = th_inf, rho_t
        ctx.prec = PREC_INT
        self._mk()
        c = consts()
        self.steps, self.sig_end, self.r_end = integrate(
            self.prof, self.sgn, c['rP'],
            lambda s, r: s >= self.sb and in_disc(r, self.hc, rho_t), hmax=8.0)
        ctx.prec = PREC_CHK
        self._mk()
        self.c = consts()
        self.geom()

    def _mk(self):
        self.th_inf = A(self.th_inf_f)
        self.prof = Profile([(0.0, self.sd, const_piece(arb(0))),
                             (self.sd, self.sb, smoothstep_piece(self.sd, self.sb, arb(0), self.th_inf)),
                             (self.sb, None, const_piece(self.th_inf))])

    def geom(self):
        e = (acb(0, 1) * acb(self.th_inf)).exp()
        self.sq = square(A(self.hc), A(self.rho_t))
        if self.side == 'L':
            t = (e * Fq_plus(self.sq)).real
            tail_ok = bool(t > 0)
        else:
            t = (e * Fq_c(self.sq)).real
            tail_ok = bool(t < 0)
        ok, info = slit_check(self.steps, self.hc, self.Drad, self.rho_t, nsub=4)
        ang_ok = bool(self.th_inf > 0) and bool(self.th_inf < arb.pi() / 2)
        self.geom_ok = ok and tail_ok and ang_ok and bool(A(self.rho_t) < A(self.Drad))
        self.geom_info = dict(slit=info, tail_lemma=[float(t.lower()), float(t.upper())],
                              ok=self.geom_ok, nsteps=len(self.steps), sig_end=self.sig_end)

    def crit(self, E, gam, h0):
        sqE = E.sqrt()
        sd, sb = A(self.sd), A(self.sb)
        thi = self.th_inf
        c2i, s2i = (2 * thi).cos(), (2 * thi).sin()
        zero = arb(0)
        g2 = gam * gam

        def fn(pi, Sig, R):
            v0, v1 = V0V1(R)
            if pi == 0:
                Aq = v0.real - E
                Cq = v1.real + g2
                if not finite(Aq, Cq):
                    return False
                return bool(Aq.lower() + h0 * h0 * min(Cq.lower(), zero) > 0)
            if pi == 2:
                c2, s2, thp = c2i, s2i, zero
            else:
                z = (Sig - sd) / (sb - sd)
                th = thi * (3 * z * z - 2 * z * z * z)
                thp = thi * 6 * z * (1 - z) / (sb - sd)
                c2, s2 = (2 * th).cos(), (2 * th).sin()
            Aq = c2 * (v0.real - E) - s2 * v0.imag
            B1 = -2 * sqE * gam * s2
            Cq = c2 * (v1.real + g2) - s2 * v1.imag - thp * thp / 4
            if not finite(Aq, B1, Cq):
                return False
            return bool(Aq.lower() + h0 * min(B1.lower(), zero) + h0 * h0 * min(Cq.lower(), zero) > 0)
        return fn

    def check(self, E, gam, h0, max_depth=40):
        if not self.geom_ok:
            return False, 'geom', 0
        fn = self.crit(E, gam, h0)
        st = [0]
        ok, where = check_path(self.steps, fn, max_depth, stats=st)
        if not ok:
            return False, where, st[0]
        if not fn(2, None, self.sq):
            return False, 'tail', st[0]
        return True, None, st[0]


def ycell(k):
    return Q_(9, 25) * Q_(47, 50) ** (k + 1), Q_(9, 25) * Q_(47, 50) ** k


def main():
    side = sys.argv[1]
    params = load_params(side)
    ncell = 49 if side == 'L' else 29
    k0, k1 = (int(sys.argv[2]), int(sys.argv[3])) if len(sys.argv) > 3 else (0, ncell - 1)
    ctx.prec = PREC_CHK
    c = consts()
    h0 = 1 / arb(110).sqrt()
    out = open('../logs/cert_modeC_%s_%d_%d.jsonl' % (side, k0, k1), 'w')
    allok = True
    for k in range(k0, k1 + 1):
        t1 = time.time()
        sd, ramp, thi, rho_t = params[k]
        ya, yb = ycell(k)
        hp = HalfPath(side, sd, ramp, thi, rho_t)
        c = consts()
        gam = interval(0, c['a0'])
        Ea, Eb = A(ya) ** 2 * c['Om2'], A(yb) ** 2 * c['Om2']
        # adaptive subdivision of the E-cell (at most 2^5 pieces)
        work = [(Ea, Eb, 0)]
        ok = True; npieces = 0; evals = 0; where = None
        while work:
            a, b, d = work.pop()
            o, w, ne = hp.check(a.union(b), gam, h0)
            evals += ne
            if o:
                npieces += 1
                continue
            if d >= 5 or w == 'geom':
                ok = False; where = w
                break
            m = (a + b) / 2
            work.append((a, m, d + 1)); work.append((m, b, d + 1))
        # endpoint decay: q = wR sin(th_inf) - gamma cos(th_inf) > 0 at smallest wR (L=110, E=Ea)
        q = (110 * Ea).sqrt() * hp.th_inf.sin() - c['a0'] * hp.th_inf.cos()
        qok = bool(q > 0)
        rec = dict(side=side, k=k, y=[float(ya.p) / float(ya.q), float(yb.p) / float(yb.q)], ok=ok and qok,
                   E_pieces=npieces, evals=evals, where=str(where), q_ok=qok,
                   wR_min_over_km=float(((110 * Ea).sqrt() / c['km']).lower()),
                   params=dict(sd=sd, ramp=ramp, th_inf=thi, rho_t=rho_t), geom=hp.geom_info,
                   secs=round(time.time() - t1, 2))
        allok = allok and rec['ok']
        print(json.dumps(rec), flush=True)
        out.write(json.dumps(rec) + '\n'); out.flush()
    print('ALL OK' if allok else 'SOME FAIL', 'secs %.1f' % (time.time() - t0))
    out.write(json.dumps(dict(all_ok=allok, secs=time.time() - t0)) + '\n')


if __name__ == '__main__':
    main()
