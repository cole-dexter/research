"""C-I part; see cert_ray.py. (a) high-frequency ray theta = 3pi/8, g = 0, for l = 0..39, and C-I (y >= 513/500, all L >= 110).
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
print('tail lemma left : Re(e^{i th} f/(r-r+)) in', tl, tailL)
print('tail lemma right: Re(e^{i th} f/(r-rc)) in', tr, tailR)
geom_ok = okL and okR and tailL and tailR

a0 = c['a0']
allok = geom_ok
# ---- C-I, pointwise version and paper's sup version
h0 = 1 / arb(110).sqrt()
yI = A(Q_(513, 500))
EI = yI * yI * c['Om2']
base = EI - 2 * EI.sqrt() * a0 * h0 - a0 * a0 * h0 * h0


def ci_fn(pi, Sig, R):
    v0, v1 = V0V1(R)
    x0 = v0.real + v0.imag
    x1 = v1.real + v1.imag
    worst1 = max(x1.upper(), arb(0))
    return bool(base - x0 - h0 * h0 * worst1 > 0)


st = [0]
ci_ok = check_path(sL, ci_fn, stats=st)[0] and check_path(sR, ci_fn, stats=st)[0] \
    and ci_fn(0, None, sqL) and ci_fn(0, None, sqR)
f0 = lambda pi, Sig, R: (lambda v: v[0].real + v[0].imag)(V0V1(R))
f1 = lambda pi, Sig, R: (lambda v: v[1].real + v[1].imag)(V0V1(R))
S0lo, S0up = max(sup_on_path(sL, f0, 3e-10), sup_on_path(sR, f0, 3e-10))
S0up = max(S0up, f0(0, None, sqL).upper(), f0(0, None, sqR).upper())
a_, b_ = sup_on_path(sL, f1, 1e-9); a2, b2 = sup_on_path(sR, f1, 1e-9)
S1lo = max(a_, a2); S1up = max(b_, b2, f1(0, None, sqL).upper(), f1(0, None, sqR).upper())
paper_form = base - S0up - h0 * h0 * max(S1up, arb(0))
print('C-I pointwise ok:', ci_ok, 'evals', st[0])
print('S0 in [%s, %s]' % (S0lo.str(20, radius=False), S0up.str(20, radius=False)))
print('S1 in [%s, %s]' % (S1lo.str(20, radius=False), S1up.str(20, radius=False)))
print('Omega^2 =', c['Om2'].str(25))
print('C-I paper form LHS lower bound:', paper_form.lower().str(10), bool(paper_form > 0))
dmono = 2 * yI * c['Om2'] - 2 * c['Om'] * a0 * h0
print('monotonicity in y: d/dy at y_I =', dmono.str(10), bool(dmono > 0))
allok = allok and ci_ok and bool(paper_form > 0) and bool(dmono > 0)
json.dump(dict(geom=dict(left=infoL, right=infoR, tailL=tailL, tailR=tailR),                CI=dict(pointwise=ci_ok, S0=[S0lo.str(20, radius=False), S0up.str(20, radius=False)],
                       S1=[S1lo.str(20, radius=False), S1up.str(20, radius=False)],
                       lhs_lower=paper_form.lower().str(12)), all_ok=allok,
               secs=time.time() - t0), open('../logs/cert_CI.json', 'w'), indent=1)
print('ALL OK' if allok else 'SOME FAIL', 'secs %.1f' % (time.time() - t0))
