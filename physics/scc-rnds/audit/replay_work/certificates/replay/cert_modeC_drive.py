"""Drive mode-C half-cell certificates downward in y from 0.36 (Claude, r19). Cells shrink geometrically (ratio 0.94).
Per half, try a parameter list; record to cert_modeC_cells.jsonl. Stops a side after 3 consecutive failing cells."""
import math, json, time, sys
from scipy.integrate import quad
from scipy.optimize import brentq
from t3_rl import f, rp, rc, rph, Om, kp, kc
import cert_modeC as MC

V0 = lambda r: f(r) / r ** 2
def sd(side, d, E):
    if side == "L":
        r = brentq(lambda r: V0(r) - math.exp(d) * E, rp + 1e-15, rph); return quad(lambda x: 1 / f(x), r, rph, limit=400)[0]
    r = brentq(lambda r: V0(r) - math.exp(d) * E, rph, rc - 1e-15); return quad(lambda x: 1 / f(x), rph, r, limit=400)[0]

PL = [(2.0, 1.0, 70), (2.0, 1.5, 75), (3.0, 2.0, 80), (2.0, 2.0, 80), (3.0, 4.5, 80)]
PR = [(2.0, 4.5, 75), (2.0, 4.5, 80), (3.0, 4.5, 85), (2.0, 8.0, 85)]
import os
out = open("cert_modeC_cells_L%s.jsonl" % os.environ.get("R19_L0", "1640"), "a")
y_top = float(sys.argv[1]) if len(sys.argv) > 1 else 0.36
y_min = float(sys.argv[2]) if len(sys.argv) > 2 else 0.003
fails = {"L": 0, "R": 0}
y2 = y_top
while y2 > y_min and (fails["L"] < 3 or fails["R"] < 3):
    y1 = y2 * 0.94
    E1, E2 = (y1 * Om) ** 2, (y2 * Om) ** 2
    for side, plist in (("L", PL), ("R", PR)):
        if fails[side] >= 3:
            continue
        kap = kp if side == "L" else kc
        res = None
        for (d, rz, th) in plist:
            t = time.time()
            try:
                r = MC.half_cell(side, E1, E2, round(sd(side, d, E2), 3), round(rz / (2 * kap), 3), math.radians(th))
            except Exception as ex:
                r = dict(ok=False, reason=str(ex)[:120])
            r.update(side=side, y=[y1, y2], d=d, secs=round(time.time() - t, 1))
            res = r
            if r.get("ok"):
                break
        out.write(json.dumps(res, default=str) + "\n"); out.flush()
        fails[side] = 0 if res.get("ok") else fails[side] + 1
        print(side, f"y=[{y1:.5f},{y2:.5f}]", "PASS" if res.get("ok") else "FAIL", res.get("worst"), res.get("first_fail") if not res.get("ok") else "", flush=True)
    y2 = y1
