"""(a) high-frequency ray theta = 3pi/8, g = 0, for l = 0..39, and C-I (y >= 513/500, all L >= 110).
Proves, for each l:  sup_{ray u tail discs} [L(Re V0+Im V0) + Re V1+Im V1] < R^2 - 2 R a0 - a0^2
(=> sqrt2 B > 0 for all omega_R >= R_l, gamma in [0,a0]), plus tail-disc lemma, C-VI', q>0."""
import sys, json, time
from core import *

SUPP = '/home/user/research/physics/scc-rnds/research/src/zenodo-24285821/supp/rnds-scc-supplement/certificates/'
t0 = time.time()
c = consts()
th = 3 * arb.pi() / 8
prof = Profile([(0.0, None, const_piece(th))])
TL, TR = Q_(1, 100), Q_(1, 50)
sL, sigL, rL = integrate(prof, -1, c['rP'], lambda s, r: in_disc(r, RP, TL))
sR, sigR, rR = integrate(prof, +1, c['rP'], lambda s, r: in_disc(r, RC, TR))
print('paths: left %d steps to |s|=%.4f, right %d steps to s=%.4f' % (len(sL), sigL, len(sR), sigR))
ctx.prec = PREC_CHK
c = consts()
okL, infoL = slit_check(sL, RP, Q_(1, 20), TL, nsub=8)
okR, infoR = slit_check(sR, RC, Q_(1), TR, nsub=8)
print('C-VI\' left :', okL, infoL)
print('C-VI\' right:', okR, infoR)
# tail lemma
e = acb(0, 1) * acb(th)
e = e.exp()
sqL, sqR = square(A(RP), A(TL)), square(A(RC), A(TR))
tl = (e * Fq_plus(sqL)).real
tr = (e * Fq_c(sqR)).real
tailL = bool(tl > 0); tailR = bool(tr < 0)
print('tail lemma left : Re(e^{i th} f/(r-r+)) >=', float(tl.lower()), tailL)
print('tail lemma right: Re(e^{i th} f/(r-rc)) <=', float(tr.upper()), tailR)
geom_ok = okL and okR and tailL and tailR

# R_l
Rl = {}
pl = ['126/5', '20', '152/5', '204/5', '256/5', '306/5', '358/5', '82', '462/5', '514/5']
for l, sR_ in enumerate(pl):
    Rl[l] = Q_(*[int(x) for x in (sR_.split('/') + ['1'])[:2]])
rows = json.load(open(SUPP + 'rl_highfreq.json'))['rows']
for row in rows:
    l = row['ell']
    q = Q_(*[int(x) for x in (row['R_over_km'].split('/') + ['1'])[:2]])
    if l <= 9:
        assert q == Rl[l], (l, q, Rl[l])
    Rl[l] = q
a0 = c['a0']


def valfn(L):
    def fn(pi, Sig, R):
        v0, v1 = V0V1(R)
        return L * (v0.real + v0.imag) + v1.real + v1.imag
    return fn


out = []
allok = geom_ok
for l in sorted(Rl):
    L = l * (l + 1)
    R = A(Rl[l]) * c['km']
    thr = R * R - 2 * R * a0 - a0 * a0
    vf = valfn(L)
    chk = lambda pi, Sig, RR: bool(vf(pi, Sig, RR) < thr)
    st = [0]
    ok1, w1 = check_path(sL, chk, stats=st)
    ok2, w2 = check_path(sR, chk, stats=st)
    ok3 = bool(vf(0, None, sqL) < thr) and bool(vf(0, None, sqR) < thr)
    ok = ok1 and ok2 and ok3
    # sup enclosure -> min sqrt2*B and critical R
    lo1, up1 = sup_on_path(sL, vf, 1e-6 * float(thr.mid()))
    lo2, up2 = sup_on_path(sR, vf, 1e-6 * float(thr.mid()))
    sup_up = max(up1, up2, vf(0, None, sqL).upper(), vf(0, None, sqR).upper())
    sup_lo = max(lo1, lo2)
    minB = (thr - sup_up) / arb(2).sqrt()
    Rcrit = (a0 + (2 * a0 * a0 + sup_up).sqrt()) / c['km']
    rec = dict(l=l, R_over_km=str(Rl[l]), ok=ok, evals=st[0], sup=[float(sup_lo), float(sup_up)],
               minB_lower=float(minB.lower()), Rcrit_over_km_upper=float(Rcrit.upper()),
               q_minus_pos=bool(R * arb(th).sin() - a0 * arb(th).cos() > 0))
    allok = allok and ok and rec['q_minus_pos']
    out.append(rec)
    print(rec, flush=True)

json.dump(dict(geom=dict(left=infoL, right=infoR, tailL_lower=float(tl.lower()), tailR_upper=float(tr.upper())),
               rows=out, all_ok=allok, secs=time.time() - t0), open('../logs/cert_ray.json', 'w'), indent=1)
print('ALL OK' if allok else 'SOME FAIL', 'secs %.1f' % (time.time() - t0))
