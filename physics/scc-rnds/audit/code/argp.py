"""Audit-own rigorous zero count of the Wronskian in the rectangle
     [-1/8, R_l + 1/8] x [-61/100, 1/8]   (units of kappa_-)
by the argument principle on the boundary, using Taylor models (tm.py) on discs centred on the boundary.
Usage: python3 argp.py ELL [K]
Rigour: on every sub-interval of the boundary an Arb enclosure of Wt (convex ball) excludes 0, hence the variation of
arg Wt along it equals the principal Arg of the ratio of end values; the sum over the closed contour is 2 pi * (#zeros).
"""
import sys, json, time, os
from fractions import Fraction as Fr
from flint import arb, acb, acb_poly, fmpq, ctx
import tm
ctx.prec = int(os.environ.get('AUD_PREC', '256'))
RL = {0: Fr(126, 5), 1: Fr(20), 2: Fr(152, 5), 3: Fr(204, 5), 4: Fr(256, 5), 5: Fr(306, 5), 6: Fr(358, 5), 7: Fr(82), 8: Fr(462, 5), 9: Fr(514, 5)}
def A(fr): return arb(fmpq(fr.numerator, fr.denominator))
DIRS = {(1, 0): acb(1), (0, 1): acb(0, 1), (-1, 0): acb(-1), (0, -1): acb(0, -1)}

def segment(l, cre, cim, tau, d, K, mmax=512):
    """TM on disc centre (cre+i cim), radius tau; check the diameter in direction d. returns (ok, arg increment arb, m, info)"""
    wc = acb(A(cre), A(cim))
    W = tm.W_tm(l, wc, A(tau), K)
    p = W.p; dp = p.derivative(); e = W.e
    eb = acb(arb(0, e), arb(0, e))
    dd = DIRS[d]
    m = 8
    while m <= mmax:
        ok = True
        for j in range(m):
            tmid = Fr(2 * j + 1, m) - 1; hw = Fr(1, m)
            smid = dd * A(tmid); S = dd * arb(A(tmid).mid(), A(hw).upper() if False else float(hw) * (1 + 1e-15))
            E = p(smid) + dp(S) * (S - smid) + eb
            if not (E.abs_lower() > 0): ok = False; break
        if ok: break
        m *= 2
    if not ok: return False, None, m, dict(rem=float(e.upper()), p0=float(abs(p.coeffs()[0]).mid()))
    tot = arb(0); prev = None
    for j in range(m + 1):
        t = Fr(2 * j, m) - 1
        v = p(dd * A(t)) + eb
        if prev is not None:
            tot += (v / prev).arg()
        prev = v
    if not (tot.rad() < 1e-6): return False, None, m, dict(rem=float(e.upper()), p0=float(abs(p.coeffs()[0]).mid()), why='arg enclosure too wide')
    return True, tot, m, dict(rem=float(e.upper()), p0=float(abs(p.coeffs()[0]).mid()))

def run(l, K=24, out=None, taumax=Fr(4)):
    x0, x1, y0, y1 = Fr(-1, 8), (RL[l] if l in RL else Fr(os.environ['AUD_R'])) + Fr(1, 8), Fr(os.environ.get('AUD_Y0', '-61/100')), Fr(1, 8)
    edges = [((x0, y0), (x1, y0), (1, 0)), ((x1, y0), (x1, y1), (0, 1)), ((x1, y1), (x0, y1), (-1, 0)), ((x0, y1), (x0, y0), (0, -1))]
    total = arb(0); nseg = 0; t0 = time.time(); tau = Fr(1, 4)
    for (a, b, d) in edges:
        length = abs(b[0] - a[0]) + abs(b[1] - a[1]); pos = Fr(0)
        while pos < length:
            tau = min(tau * 2, taumax)
            while True:
                if pos + 2 * tau > length: tau = (length - pos) / 2
                c = (a[0] + d[0] * (pos + tau), a[1] + d[1] * (pos + tau))
                try:
                    ok, inc, m, info = segment(l, c[0], c[1], tau, d, K)
                except (AssertionError, RuntimeError, ZeroDivisionError) as ex:
                    ok = False; info = dict(err=str(ex)[:80]); m = 0
                if ok: break
                tau = tau / 2
                if tau < Fr(1, 200): raise RuntimeError(f'cannot certify near {c}: {info}')
            total += inc; pos += 2 * tau; nseg += 1
            rec = dict(l=l, c=[str(c[0]), str(c[1])], tau=str(tau), dir=d, m=m, inc=inc.str(12), **info)
            if out: out.write(json.dumps(rec) + '\n'); out.flush()
    wind = total / (2 * arb.pi())
    res = dict(l=l, kind='total', rect=[str(x0), str(x1), str(y0), str(y1)], winding=wind.str(15), unique_int=str(wind.unique_fmpz()), nseg=nseg, secs=round(time.time() - t0, 1), K=K, prec=ctx.prec)
    if out: out.write(json.dumps(res) + '\n'); out.flush()
    return res

if __name__ == '__main__':
    l = int(sys.argv[1]); K = int(sys.argv[2]) if len(sys.argv) > 2 else 24
    os.makedirs('argp_out', exist_ok=True)
    with open(f"argp_out/l{l}{os.environ.get('AUD_TAG','')}.jsonl", 'w') as out:
        print(run(l, K, out), flush=True)
