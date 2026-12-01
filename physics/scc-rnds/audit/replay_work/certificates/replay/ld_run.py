"""r19 LD certificate driver (Claude, phase 3). For each l, certify W_l(w) != 0 on [0, R_l] x [-alpha0, 0] (units k-),
using a disc cover (exact rational centres), Taylor models in delta (rig_tm2), adaptive K and 4-way subdivision.
For l = 0 a Rouche disc D(0, 2/5) proves exactly one zero there (the exact zero w = 0).
Conjugate symmetry W(-conj w) = conj W(w) covers Re w < 0 (proved in the theorem package, not here).

Output: one JSON line per disc to ld_out/l{ell}.jsonl (record contract v1, see LD_CONTRACT below).
Usage: python ld_run.py ELL [ELL ...]
"""
import sys, os, json, time, hashlib, math
from fractions import Fraction as F
from flint import acb, arb, ctx
from rig_wronski import Instance, frac_arb
import rig_tm2 as RT

ctx.prec = 256
LD_CONTRACT = "r19-LD-v2 (full-height 32/5 blocks): record = {ell, kind(cover|rouche), cx, cy (centre/k-, exact rationals), eps (radius/k-, rational), "\
              "rect [x0,x1,y0,y1] (the axis box this disc is responsible for, /k-), K, prec, lower (rigorous lower bound of |W| on the disc, "\
              "or for rouche: |p1|eps - |p0| - sum_{k>=2}|p_k|eps^k - rem), rem, pass, secs, code_sha256}"
HERE = os.path.dirname(os.path.abspath(__file__))
SHA = hashlib.sha256(b"".join(open(os.path.join(HERE, f), "rb").read() for f in ("ld_run.py", "rig_tm2.py", "rig_wronski.py"))).hexdigest()
ALPHA0 = F(3, 5)
# R_l (units k-): from the float P5 run (theta = 3pi/8 ray) times 1.15 plus 4, rounded up to a multiple of 2/5.
P5 = json.load(open(os.path.join(HERE, "R_l_P5.json")))


def R_cover(ell):
    r = 1.15 * P5[str(ell)] + 4
    return F(math.ceil(r / 0.4) * 2, 5)


inst = Instance(F(19, 20), 1, 2)
KM = frac_arb(inst.km)


def certify_disc(ell, cx, cy, eps, Ks=(24, 32)):
    wc = acb(frac_arb(cx), frac_arb(cy)) * KM
    for K in Ks:
        t = time.time()
        try:
            W, ns = RT.W_tm(inst, ell, wc, frac_arb(eps) * KM, K=K)
            lb = W.sup_lower_at0()
            tilt = None
            if not lb > 0:
                # exponential tilt: G(delta) = W(delta) exp(-a delta) has the same zeros; a = p1/p0 (any a is valid).
                c = W.p.coeffs()
                a = acb(c[1].mid()) / acb(c[0].mid())
                G = W * RT.tm_exp_linear(acb(0), -a)
                lb = G.sup_lower_at0()
                tilt = a.str(6)
            ok = bool(lb > 0)
            rec = dict(K=K, lower=float(lb.mid()), lower_str=lb.str(5), rem=float(W.e.mid()), tilt=tilt, pass_=ok, secs=time.time() - t)
        except Exception as ex:
            rec = dict(K=K, lower=None, rem=None, pass_=False, secs=time.time() - t, err=str(ex)[:200])
        if rec["pass_"]:
            return rec
    return rec


def cover_rect(ell, x0, x1, y0, y1, out, depth=0):
    """certify the axis box [x0,x1]x[y0,y1] with one disc (centre, radius = half-diagonal); subdivide on failure."""
    cx, cy = (x0 + x1) / 2, (y0 + y1) / 2
    hx, hy = (x1 - x0) / 2, (y1 - y0) / 2
    eps2 = hx * hx + hy * hy
    eps = F(math.isqrt(eps2.numerator * 10 ** 12 // eps2.denominator) + 1, 10 ** 6)  # rational upper bound of sqrt
    assert eps * eps >= eps2
    rec = certify_disc(ell, cx, cy, eps)
    row = dict(ell=ell, kind="cover", cx=str(cx), cy=str(cy), eps=str(eps), rect=[str(x0), str(x1), str(y0), str(y1)],
               prec=ctx.prec, depth=depth, code_sha256=SHA, **{("pass" if k == "pass_" else k): v for k, v in rec.items()})
    out.write(json.dumps(row) + "\n"); out.flush()
    if rec["pass_"]:
        return True
    if depth >= 4:
        return False
    xm, ym = cx, cy
    return all([cover_rect(ell, x0, xm, y0, ym, out, depth + 1), cover_rect(ell, xm, x1, y0, ym, out, depth + 1),
                cover_rect(ell, x0, xm, ym, y1, out, depth + 1), cover_rect(ell, xm, x1, ym, y1, out, depth + 1)])


def rouche0(out, rho=F(2, 5)):
    wc = acb(0)
    RT.TM.K = 24
    W, ns = RT.W_tm(inst, 0, wc, frac_arb(rho) * KM, K=24)
    c = W.p.coeffs()
    eps = RT.TM.eps
    val = c[1].abs_lower() * eps - c[0].abs_upper() - RT.TM.pnorm(c[2:], 2) - W.e
    ok = bool(val > 0)
    row = dict(ell=0, kind="rouche", cx="0", cy="0", eps=str(rho), rect=None, K=24, prec=ctx.prec, lower=float(val.mid()),
               lower_str=val.str(5), rem=float(W.e.mid()), p0=c[0].str(5), p1=c[1].str(8), **{"pass": ok}, code_sha256=SHA)
    out.write(json.dumps(row) + "\n"); out.flush()
    return ok


def run(ell):
    os.makedirs(os.path.join(HERE, "ld_out"), exist_ok=True)
    R = R_cover(ell)
    path = os.path.join(HERE, "ld_out", f"l{ell}.jsonl")
    done = set()
    if os.path.exists(path):
        for line in open(path):
            d = json.loads(line)
            # resume only from complete blocks: a passing depth-0 record, or an explicit block_done marker
            if d["kind"] == "cover" and d.get("depth", 0) == 0 and d.get("pass"):
                done.add(tuple(d["rect"]))
            if d["kind"] == "block_done" and d.get("pass"):
                done.add(tuple(d["rect"]))
    t0 = time.time()
    allok = True
    with open(path, "a") as out:
        if ell == 0 and not any(json.loads(l)["kind"] == "rouche" for l in open(path)):
            allok &= rouche0(out)
        # v2 layout: full-height blocks [x, x+32/5] x [-3/5, 0], subdivided 4-way on failure (depth <= 3).
        # l = 0: [0,1/5]x[-3/10,0] lies in D(0,2/5) (corner distance 0.36); cover [0,1/5]x[-3/5,-3/10] and [1/5,3/5]x[-3/5,0]
        # separately (both at distance >= 0.46 resp. 0.5 from w = 0), then blocks from 3/5.
        blocks = []
        x = F(0)
        if ell == 0:
            blocks += [(F(0), F(1, 5), -ALPHA0, -ALPHA0 / 2), (F(1, 5), F(3, 5), -ALPHA0, F(0))]
            x = F(3, 5)
        while x < R:
            blocks.append((x, x + F(32, 5), -ALPHA0, F(0)))
            x = x + F(32, 5)
        for (x0, x1, y0, y1) in blocks:
            key = (str(x0), str(x1), str(y0), str(y1))
            if key not in done:
                okb = cover_rect(ell, x0, x1, y0, y1, out)
                out.write(json.dumps(dict(ell=ell, kind="block_done", rect=list(key), **{"pass": bool(okb)}, code_sha256=SHA)) + chr(10)); out.flush()
                allok &= okb
    print(f"l={ell} R={float(R)} done in {time.time()-t0:.0f}s all_pass={allok}", flush=True)


if __name__ == "__main__":
    for e in sys.argv[1:]:
        run(int(e))
