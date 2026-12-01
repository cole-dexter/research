"""Rigorous (ball arithmetic, python-flint/Arb) verification of the three pointwise conditions on
boxes of K in the coordinates (g1, g2, beta):  phi = (0, g1, g1+g2), gaps g1, g2, g3 = 2 pi - g1 - g2.
Fundamental domain (all relabelings/reflections): g1 >= g2 >= g3.
For each box: PROVED if (some lambda_i < 0 everywhere  -> outside K)  or
  (gradG2 > 0 and c != 0 and (q != 0 or dq != 0)) on the whole box;
otherwise split, down to a minimum size; leftover boxes are written out (they hug the boundary of K)."""
import sys, time, math, json
from flint import arb, ctx
from local import quantities
ctx.prec = 64
class NM:
    sin = staticmethod(lambda t: t.sin()); cos = staticmethod(lambda t: t.cos()); sqrt = staticmethod(lambda t: t.sqrt())
    zero = arb(0); one = arb(1)
PI = arb.pi()
def ball(lo, hi): return arb((lo+hi)/2, (hi-lo)/2*(1+1e-12)+1e-300)
def test(box):
    (a1, b1), (a2, b2), (a3, b3) = box
    g1, g2, be = ball(a1, b1), ball(a2, b2), ball(a3, b3)
    g3 = 2*PI - g1 - g2
    # outside the fundamental domain or outside the gap range?
    if (g1 - PI) > 0 or (g3 - PI) > 0 or (g2 - g1) > 0 or (g3 - g2) > 0: return "out"
    try:
        Q = quantities([arb(0), g1, g1+g2], be, NM)
    except ZeroDivisionError:
        return None
    lam = Q['lam']
    if any((not l.is_finite()) for l in lam): return None
    if any(l < 0 for l in lam): return "out"
    if not (Q['gradG2'] > 0): return None
    for nme in ("a", "b"):
        o = Q[nme]
        if not (o['knorm2'] > 0): continue
        c = o['c']
        if not (c.is_finite() and (c > 0 or c < 0)): continue
        q, dq = o['q'], o['dq']
        if (q > 0 or q < 0) or (dq > 0 or dq < 0): return "ok"
    return None
def run(box, minw, stats, left):
    stack = [box]
    while stack:
        b = stack.pop()
        r = test(b)
        if r == "out": stats[0] += 1; continue
        if r == "ok":
            stats[1] += 1; stats[3] += (b[0][1]-b[0][0])*(b[1][1]-b[1][0])*(b[2][1]-b[2][0]); continue
        w = [hi-lo for lo, hi in b]; i = max(range(3), key=lambda j: w[j])
        if w[i] < minw:
            stats[2] += 1; left.append(b); continue
        m = (b[i][0]+b[i][1])/2
        for half in ((b[i][0], m), (m, b[i][1])):
            nb = list(b); nb[i] = half; stack.append(tuple(nb))
if __name__ == "__main__":
    import multiprocessing as mp
    minw = float(sys.argv[1]); nb = int(sys.argv[2])
    # g1 in [2pi/3, pi], g2 in [pi/2, pi], beta in [0, 2pi]
    cells = []
    for i in range(nb):
        for j in range(nb):
            for k in range(2*nb):
                cells.append(((2*math.pi/3 + (math.pi/3)*i/nb, 2*math.pi/3 + (math.pi/3)*(i+1)/nb),
                              (math.pi/2 + (math.pi/2)*j/nb, math.pi/2 + (math.pi/2)*(j+1)/nb),
                              (2*math.pi*k/(2*nb), 2*math.pi*(k+1)/(2*nb))))
    def work(c):
        st = [0, 0, 0, 0.0]; left = []; run(c, minw, st, left); return st, left
    t0 = time.time(); tot = [0, 0, 0, 0.0]; left = []
    with mp.Pool(4) as p:
        for st, lf in p.imap_unordered(work, cells, chunksize=4):
            for i in range(4): tot[i] += st[i]
            left += lf
    print("minw", minw, "boxes out/ok/left:", tot[:3], "verified volume %.5f" % tot[3], "time %.0fs" % (time.time()-t0))
    json.dump(left, open("left_%g.json" % minw, "w"))
