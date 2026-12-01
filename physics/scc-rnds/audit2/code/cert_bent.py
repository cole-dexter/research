"""(b) bent family, 89/250 <= y <= 513/500, all L >= 110, gamma in [0, a0].
Whole path through r_P: theta = pi/4 + delta(|s|), g = sqrt(L) G(s).
Own implementation; path parameter sets are those quoted in the paper (sect. 5.3).
usage: cert_bent.py [first_cell last_cell]   (cells j: y in [89/250 + j/100, 89/250 + (j+1)/100], j=0..66)
"""
import sys, json, time
from core import *

t0 = time.time()
PARSETS = {  # name: (dc, d_out, s0, w, kK, s1)
    'P15_03': (0.0, 0.3, 15.0, 15.0, 0.85, 14.9),
    'P25_03': (0.0, 0.3, 25.0, 15.0, 0.85, 14.9),
    'P25_04': (0.0, 0.4, 25.0, 15.0, 0.85, 14.9),
}
S_CORE = 1.0
TL, TR = Q_(1, 100), Q_(1, 50)


class BentPath:
    def __init__(self, name):
        dc, dout, s0, w, kK, s1 = PARSETS[name]
        assert dc == 0.0
        self.name = name
        self.s0, self.s1, self.send = s0, s1, s0 + w
        ctx.prec = PREC_INT
        self._mk()
        c = consts()
        self.half = {}
        for sgn, hc, tr in ((-1, RP, TL), (+1, RC, TR)):
            steps, sig, r = integrate(self.prof, sgn, c['rP'],
                                      lambda s, r, hc=hc, tr=tr: s >= self.send and in_disc(r, hc, tr))
            self.half[sgn] = steps
        ctx.prec = PREC_CHK
        self._mk()
        self.geom()

    def _mk(self):
        dc, dout, s0, w, kK, s1 = PARSETS[self.name]
        q = arb.pi() / 4
        self.th_in, self.th_out = q, q + A(dout)
        self.dth = A(dout)
        self.prof = Profile([(0.0, s0, const_piece(q)),
                             (s0, s0 + w, smoothstep_piece(s0, s0 + w, q, q + A(dout))),
                             (s0 + w, None, const_piece(q + A(dout)))],
                            extra_breaks=(S_CORE, s1))
        c = consts()
        self.c = c
        self.K = A(kK) * c['Om'] * c['lam']

    def geom(self):
        e = (acb(0, 1) * acb(self.th_out)).exp()
        self.sqL, self.sqR = square(A(RP), A(TL)), square(A(RC), A(TR))
        tl = (e * Fq_plus(self.sqL)).real
        tr = (e * Fq_c(self.sqR)).real
        okL, iL = slit_check(self.half[-1], RP, Q_(1, 20), TL, nsub=8)
        okR, iR = slit_check(self.half[+1], RC, Q_(1), TR, nsub=8)
        self.geom_ok = okL and okR and bool(tl > 0) and bool(tr < 0)
        self.geom_info = dict(slitL=iL, slitR=iR, tailL_lower=float(tl.lower()), tailR_upper=float(tr.upper()),
                              ok=self.geom_ok,
                              end_sigma=[self.half[-1][-1].sig0, self.half[1][-1].sig0])
        # ---- core: A = -Im V0 - G^2 >= s^2 * Atilde, Atilde > 0 on 0<|s|<=S_CORE
        c = self.c
        core_ok = True
        at_min = None
        for sgn in (-1, 1):
            H = None
            mrun = None
            for st in self.half[sgn]:
                if st.sig0 >= S_CORE:
                    break
                nsub = 4
                for j in range(nsub):
                    ta, tb = st.h * j / nsub, st.h * (j + 1) / nsub
                    Rj = st.eval(ta.union(tb))
                    H = Rj if H is None else H.union(Rj)
                    m = (f_c(H) * (Rj - acb(c['rP2'])) * f_c(Rj) / (Rj * Rj * Rj * Rj * Rj)).real
                    ml = m.lower()
                    mrun = ml if mrun is None else min(mrun, ml)
                    ua = (arb(st.sig0) + ta) / A(self.s1)
                    wa = 1 - ua * ua
                    at = mrun - self.K * self.K * wa * wa * wa * wa
                    if not bool(at > 0):
                        core_ok = False
                    al = at.lower()
                    at_min = al if at_min is None else min(at_min, al)
        self.core_ok = core_ok
        self.geom_info['core_Atilde_lower'] = float(at_min)
        self.geom_info['core_ok'] = core_ok
        self.geom_info['Om2lam2'] = float((c['Om2'] * c['lam'] ** 2).mid())

    # pointwise quantities on a sub-interval
    def crit(self, E, gam, h0, stats):
        c = self.c
        sqE = E.sqrt()
        K, s1, s0, send = self.K, A(self.s1), A(self.s0), A(self.send)
        s1f = self.s1

        def fn(pi, Sig, R, sig0=None, tail=False):
            v0, v1 = V0V1(R)
            if tail or pi == 2:
                th = self.th_out
                thp = arb(0)
            elif pi == 0:
                th = None
                thp = arb(0)
            else:
                z = (Sig - s0) / (send - s0)
                th = self.th_in + self.dth * (3 * z * z - 2 * z * z * z)
                thp = self.dth * 6 * z * (1 - z) / (send - s0)
            if th is None:
                c2, s2 = arb(0), arb(1)
            else:
                c2, s2 = (2 * th).cos(), (2 * th).sin()
            if (not tail) and sig0 < s1f:
                u = Sig / s1
                w = 1 - u * u
                G2 = K * K * Sig * Sig * w * w * w * w
                Gp = -K * w * (1 - 5 * u * u)
            else:
                G2 = arb(0); Gp = arb(0)
            Aq = c2 * (v0.real - E) - s2 * v0.imag - G2
            B1 = -2 * sqE * gam * s2 - Gp
            Cq = c2 * (v1.real + gam * gam) - s2 * v1.imag - thp * thp / 4
            if not finite(Aq, B1, Cq):
                return False
            Bl = min(B1.lower(), arb(0)); Cl = min(Cq.lower(), arb(0))
            in_core = (not tail) and sig0 < S_CORE
            if not in_core:
                if bool(Aq.lower() + h0 * Bl + h0 * h0 * Cl > 0):
                    stats['i'] += 1
                    return True
                if bool(Aq.lower() >= 0) and bool(B1.lower() + h0 * Cl > 0):
                    stats['ii'] += 1
                    return True
                return False
            else:   # A >= 0 from the factorisation; criterion (ii)
                if bool(B1.lower() + h0 * Cl > 0):
                    stats['core'] += 1
                    return True
                return False
        return fn

    def check_cell(self, E, gam, h0, max_depth=30):
        stats = dict(i=0, ii=0, core=0, evals=0)
        fn = self.crit(E, gam, h0, stats)
        if not (self.geom_ok and self.core_ok):
            return False, 'geom/core', stats
        for sgn in (-1, 1):
            for st in self.half[sgn]:
                ok, where = check_on_step(st, lambda pi, Sig, R, s=st.sig0: fn(pi, Sig, R, s), max_depth)
                if not ok:
                    return False, (sgn, where), stats
        if not fn(2, None, self.sqL, tail=True):
            return False, 'tailL', stats
        if not fn(2, None, self.sqR, tail=True):
            return False, 'tailR', stats
        return True, None, stats


def main():
    j0, j1 = (int(sys.argv[1]), int(sys.argv[2])) if len(sys.argv) > 2 else (0, 66)
    paths = {}
    ctx.prec = PREC_CHK
    c = consts()
    h0 = 1 / arb(110).sqrt()
    gam = interval(0, c['a0'])
    out = open('../logs/cert_bent_%d_%d.jsonl' % (j0, j1), 'w')
    allok = True
    for j in range(j0, j1 + 1):
        ya, yb = Q_(89, 250) + Q_(j, 100), Q_(89, 250) + Q_(j + 1, 100)
        E = interval(A(ya) ** 2 * c['Om2'], A(yb) ** 2 * c['Om2'])
        order = ['P15_03', 'P25_03', 'P25_04'] if ya >= Q_(109, 250) else (
            ['P25_03', 'P25_04', 'P15_03'] if ya >= Q_(203, 500) else ['P25_04', 'P25_03', 'P15_03'])
        t1 = time.time()
        res = None
        tried = []
        for name in order:
            if name not in paths:
                paths[name] = BentPath(name)
                print('path', name, paths[name].geom_info, flush=True)
                out.write(json.dumps(dict(path=name, params=PARSETS[name], **paths[name].geom_info)) + '\n')
            ok, where, stats = paths[name].check_cell(E, gam, h0)
            tried.append((name, ok, str(where)))
            if ok:
                res = name
                break
        rec = dict(cell=j, y=[str(ya), str(yb)], ok=res is not None, path=res, tried=tried, stats=stats,
                   secs=round(time.time() - t1, 2))
        allok = allok and rec['ok']
        print(rec, flush=True)
        out.write(json.dumps(rec) + '\n'); out.flush()
    print('ALL OK' if allok else 'SOME FAIL', 'secs %.1f' % (time.time() - t0))
    out.write(json.dumps(dict(all_ok=allok, secs=time.time() - t0)) + '\n')


if __name__ == '__main__':
    main()
