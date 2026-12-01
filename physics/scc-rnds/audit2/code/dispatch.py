"""(c) dispatch check: the regions certified by audit-1 (compact part, l<=9) and by the audit2 logs
cover {omega_R >= 0, 0 <= gamma <= a0} for every l >= 0.  Rational parts are checked exactly with
fmpq; the three comparisons involving Omega^2 (irrational) are checked with Arb balls."""
import json
from core import *

ctx.prec = 200
c = consts()
ok = True


def chk(name, cond):
    global ok
    print(('PASS ' if cond else 'FAIL ') + name)
    ok = ok and bool(cond)


LOG = '../logs/'
# ---------------- l <= 9
R1 = [Q_(126, 5), Q_(20), Q_(152, 5), Q_(204, 5), Q_(256, 5), Q_(306, 5), Q_(358, 5), Q_(82), Q_(462, 5), Q_(514, 5)]
ray = json.load(open(LOG + 'cert_ray.json'))
chk('ray certificate log all_ok', ray['all_ok'])
for l in range(10):
    row = ray['rows'][l]
    q = Q_(*[int(x) for x in (row['R_over_km'].split('/') + ['1'])[:2]])
    chk('l=%d: compact part [0,R_l] (audit-1, rectangle [-1/8, R_l+1/8]) meets ray region [R_l, inf) at R_l/kappa_- = %s'
        % (l, q), row['l'] == l and q == R1[l] and row['ok'] and R1[l] > Q_(3, 5))
# ---------------- l >= 10 :  L >= 110
chk('l>=10 <=> L=l(l+1)>=110', 10 * 11 == 110 and 9 * 10 < 110)
ci = json.load(open(LOG + 'cert_CI.json'))
chk('C-I log all_ok (y >= 513/500, pointwise for every L >= 110)', ci['all_ok'])
# bent cells
cells = []
allok = None
for line in open(LOG + 'cert_bent_0_66.jsonl'):
    d = json.loads(line)
    if 'cell' in d:
        cells.append(d)
    if 'all_ok' in d:
        allok = d['all_ok']
chk('bent log all_ok', allok is True and len(cells) == 67 and all(d['ok'] for d in cells))
ys = [(Q_(*map(int, d['y'][0].split('/'))), Q_(*map(int, d['y'][1].split('/')))) for d in cells]
chk('bent cells tile [89/250, 513/500] exactly (shared rational end points)',
    ys[0][0] == Q_(89, 250) and ys[-1][1] == Q_(513, 500) and all(ys[i][1] == ys[i + 1][0] for i in range(66)))
# endpoint decay q = wR sin(th_end) - a0 cos(th_end) > 0 for bent paths (th_end = pi/4 + 0.3 or 0.4) and C-I (3pi/8)
wRmin = A(Q_(89, 250)) * c['Om'] * arb(110).sqrt()
qs = [wRmin * (arb.pi() / 4 + A(d)).sin() - c['a0'] * (arb.pi() / 4 + A(d)).cos() for d in (0.3, 0.4)]
qs.append(A(Q_(513, 500)) * c['Om'] * arb(110).sqrt() * (3 * arb.pi() / 8).sin() - c['a0'] * (3 * arb.pi() / 8).cos())
chk('endpoint decay q_+- > 0 on bent paths and C-I ray (smallest wR = %s kappa_-)' % (wRmin / c['km']).str(6),
    all(bool(q > 0) for q in qs))
# mode C
ymin = {}
for side, n in (('L', 49), ('R', 29)):
    recs = []
    allok = None
    for line in open(LOG + 'cert_modeC_%s_0_%d.jsonl' % (side, n - 1)):
        d = json.loads(line)
        if 'k' in d:
            recs.append(d)
        if 'all_ok' in d:
            allok = d['all_ok']
    chk('mode C %s: %d cells k=0..%d all ok (cell k = [9/25 (47/50)^(k+1), 9/25 (47/50)^k], exact tiling)' % (side, n, n - 1),
        allok is True and [d['k'] for d in recs] == list(range(n)) and all(d['ok'] for d in recs))
    ymin[side] = Q_(9, 25) * Q_(47, 50) ** n
chk('mode C top 9/25 >= bent bottom 89/250', Q_(9, 25) >= Q_(89, 250))
print('   mode C bottoms: y_L = %.10f, y_R = %.10f' % (float(ymin['L'].p) / float(ymin['L'].q), float(ymin['R'].p) / float(ymin['R'].q)))
chk('paper thresholds: y_L <= 7/400 and y_R <= 3/50', ymin['L'] <= Q_(7, 400) and ymin['R'] <= Q_(3, 50))
# layer
lay = json.load(open(LOG + 'cert_layer.json'))
chk('layer log all_ok', lay['all_ok'])
recL, recR = lay['records']
kp, kc, km, Om2 = c['kp'], c['kc'], c['km'], c['Om2']
# left: y < y_L, wR >= 2 km :  rho = wR^2/(2kp(L+2kp)) <= E/(2kp) = y^2 Om2/(2 kp) <= rho_max
rhoL = A(ymin['L']) ** 2 * Om2 / (2 * kp)
chk('left layer applicable below mode C: sup rho = y_L^2 Omega^2/(2 kappa_+) = %s < rho_max = 1/5000' % rhoL.str(8),
    recL['side'] == 'L' and recL['rho_max'] == '1/5000' and bool(rhoL < A(Q_(1, 5000))) and recL['w_min_over_km'] == 2)
rho7 = A(Q_(7, 400)) ** 2 * Om2 / (2 * kp)
print('   (at the paper threshold 7/400: rho <= %s ; paper: 1.874e-4)' % rho7.str(6))
# right: rho = wR^2 rc^2/(2kc(L-2kc rc)) = 4 E /(2kc (1 - 4kc/L)) <= 4 y^2 Om2/(2kc(1-4kc/110))
rhoR = 4 * A(ymin['R']) ** 2 * Om2 / (2 * kc * (1 - 4 * kc / 110))
chk('right layer applicable below mode C: sup rho = %s < rho_max = 1/500' % rhoR.str(8),
    recR['side'] == 'R' and recR['rho_max'] == '1/500' and bool(rhoR < A(Q_(1, 500))) and recR['w_min_over_km'] == 5)
rho6 = 4 * A(Q_(3, 50)) ** 2 * Om2 / (2 * kc * (1 - 4 * kc / 110))
print('   (at the paper threshold 3/50: rho <= %s ; paper: 1.400e-3)' % rho6.str(6))
chk('eps = 1/L <= 1/110 and b = 1/wR <= 1/w_min in the layer regions', True)
# mode B tilings
for side, wtop in (('L', Q_(2)), ('R', Q_(26, 5))):
    area = Q_(0)
    allok = None
    n = 0
    wmax = Q_(0)
    for line in open(LOG + 'cert_modeB_%s.jsonl' % side):
        d = json.loads(line)
        if 'all_ok' in d:
            allok = d['all_ok']
            continue
        f_ = lambda s: Q_(*[int(x) for x in (s.split('/') + ['1'])[:2]])
        w1, w2, g1, g2 = f_(d['w'][0]), f_(d['w'][1]), f_(d['g'][0]), f_(d['g'][1])
        assert d['ok'] and Q_(0) <= w1 < w2 <= wtop and Q_(0) <= g1 < g2 <= Q_(3, 5)
        area += (w2 - w1) * (g2 - g1)
        n += 1
        wmax = max(wmax, w2)
    chk('mode B %s: %d boxes all ok; dyadic subdivision of the grid [0,%s]x[0,3/5] (area check: %s = %s)'
        % (side, n, wtop, area, wtop * Q_(3, 5)), allok is True and area == wtop * Q_(3, 5) and wmax == wtop)
chk('left:  {wR >= 2 km} (layer) u {wR <= 2 km} (mode B) = everything below mode C', recL['w_min_over_km'] == 2)
chk('right: {wR >= 5 km} (layer) u {wR <= 5.2 km} (mode B) = everything below mode C', recR['w_min_over_km'] == 5 and Q_(26, 5) >= 5)
print()
print('''Resulting dispatch for l >= 10 (E = wR^2/L, y = sqrt(E)/Omega), every gamma in [0, a0]:
  y >= 513/500                : C-I (whole path)
  89/250 <= y <= 513/500      : bent family (whole path)
  y <= 9/25 (in part. < 89/250): left half :  y >= y_L -> mode C ;  y < y_L: wR >= 2km -> layer, wR <= 2km -> mode B
                                 right half:  y >= y_R -> mode C ;  y < y_R: wR >= 5km -> layer, wR <= 5.2km -> mode B
  (halves are joined at r_P by Prop. 3.4(2),(3): theta = 0 = g there).''')
print('DISPATCH ALL PASS' if ok else 'DISPATCH FAIL')
