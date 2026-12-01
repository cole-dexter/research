"""Referee: empirical soundness test of verify2's Taylor-model enclosures: for random boxes (both charts, several
sizes) sample points inside and check that local2 values (mpmath, 30 digits) lie inside the C++ ranges."""
import sys, random, subprocess
sys.path.insert(0, '../proof')
from mpmath import mp, mpf, mpc, cos, sin, sqrt, pi, re, im, exp
from local2 import quantities2
mp.dps = 30
class NM: sqrt = staticmethod(mp.sqrt); zero = mpf(0); one = mpf(1)
random.seed(int(sys.argv[1]) if len(sys.argv) > 1 else 3)
names = ['lam0','lam1','lam2','s0','s1','s2','N','gradG2','q0','q1','dq0','dq1','chat0','chat1','kn20','kn21','P0','P1']
def point(ch, g1, p1, beta):
    mu = exp(1j*beta)/3
    if ch == 0: phi3 = g1 + p1; cu3, su3 = cos(phi3), sin(phi3)
    else:
        a = p1; e2 = exp(2j*g1); b = a + (1-a)*e2; dd = mu - b
        qa = abs(dd)**2; qb = re(b)*re(dd)+im(b)*im(dd); qc = abs(b)**2-1
        t = (sqrt(qb*qb-qa*qc)-qb)/qa; e3 = b + t*dd
        su3 = -sqrt((1-re(e3))/2); cu3 = im(e3)/(2*su3)
    cu = [mpf(1), cos(g1), cu3]; su = [mpf(0), sin(g1), su3]
    Q = quantities2(cu, su, (re(mu), im(mu)), NM)
    a_, b_ = Q['a'], Q['b']
    return Q['lam'] + Q['s'] + [Q['N'], Q['gradG2'], a_['q'], b_['q'], a_['dq'], b_['dq'], a_['chat'], b_['chat'], a_['knorm2'], b_['knorm2'], a_['dq']*a_['kt'], b_['dq']*b_['kt']]
boxes = []
for n in range(int(sys.argv[2]) if len(sys.argv) > 2 else 60):
    ch = n % 2; w = 10**(-random.uniform(0.8, 6)) if n % 3 else 0.0
    if ch == 0: c = [random.uniform(2.1, 2.94), random.uniform(1.6, 3.0), random.uniform(0, 6.28)]
    else: c = [random.uniform(2.94, 3.14159), random.uniform(0, 1), random.uniform(0, 6.28)]
    if n % 7 == 0 and ch == 1: c[0] = 3.141592653589793 - w/2      # touching g1 = pi
    boxes.append((ch, [(c[i]-w/2*(2 if i == 2 else 1), c[i]+w/2*(2 if i == 2 else 1)) for i in range(3)]))
inp = "".join("%d %s\n" % (ch, " ".join("%.17g %.17g" % b for b in bx)) for ch, bx in boxes)
out = subprocess.run(['./harness'], input=inp, capture_output=True, text=True).stdout.strip().split("\n")
viol = 0; checked = 0; nanboxes = 0; res = {}
for (ch, bx), line in zip(boxes, out):
    f = line.split(); rng = [(float(f[2*i]), float(f[2*i+1])) for i in range(18)]; verdict = int(f[36])
    res[verdict] = res.get(verdict, 0) + 1
    for _ in range(12):
        p = [mpf(random.choice([lo, hi, random.uniform(lo, hi)])) for lo, hi in bx]
        try: v = point(ch, *p)
        except ZeroDivisionError: continue
        lam = v[:3]
        for i, (lo, hi) in enumerate(rng):
            if lo != lo: continue
            checked += 1
            if not (mpf(lo) <= v[i] <= mpf(hi)):
                viol += 1; print("VIOLATION chart", ch, "box", bx, names[i], lo, hi, mp.nstr(v[i], 20), "pt", [float(t) for t in p])
        if verdict == 1:
            ok = min(lam) > -1e-25 and v[7] > 0 and ((v[12] < 0 and (v[8] != 0)) or (v[13] < 0))
            if not ok: print("PROVED BOX WITH BAD POINT", ch, bx)
        if verdict == 0 and min(lam) > 0 and min(v[3:6]) > 0 and (ch == 1 or True):
            g1, g2 = p[0], p[1]
            if ch == 1 or (g1 >= g2 >= 2*pi-g1-g2 and g1 <= pi): print("OUTSIDE BOX CONTAINS K POINT", ch, bx, [float(t) for t in p])
    nanboxes += sum(1 for lo, hi in rng if lo != lo) > 0
print("boxes", len(boxes), "verdicts", res, "containment checks", checked, "violations", viol, "boxes with some NaN range", nanboxes)
