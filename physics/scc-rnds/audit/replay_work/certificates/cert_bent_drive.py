"""Drive cert_bent over y-cells covering [Y0, 201/200] for l >= 40 (Claude, r19). Per cell: try a small parameter list,
keep the first that passes; record everything to cert_bent_cells.jsonl."""
import json, sys, time, itertools
from fractions import Fraction as Fr
import cert_bent as CB

OM2 = float(CB.OM2.mid())
Y0 = Fr(sys.argv[1]) if len(sys.argv) > 1 else Fr(1, 4)
cells = []
import os
TAG = os.environ.get("R19_L0", "1640")
y = Fr(os.environ.get("R19_YTOP", "201/200"))
step = Fr(1, 100)
while y > Y0:
    y1 = max(Y0, y - step)
    cells.append((y1, y))
    y = y1
PARAMS = [(0.0, 0.3, 15.0, 15.0, 0.85, 14.9), (0.0, 0.3, 25.0, 15.0, 0.85, 14.9), (0.0, 0.4, 25.0, 15.0, 0.85, 14.9),
          (0.0, 0.3, 40.0, 15.0, 0.7, 20.0), (0.0, 0.4, 40.0, 5.0, 0.5, 14.9), (-0.02, 0.3, 15.0, 15.0, 0.85, 14.9)]
out = open("cert_bent_cells_L%s.jsonl" % TAG, "a")
for (y1, y2) in cells:
    E1 = float(y1 * y1) * OM2; E2 = float(y2 * y2) * OM2 * (1 + 1e-12)
    if y1 < 1 < y2 or y2 >= Fr(99, 100) or y1 >= 1:
        plist = [p for p in PARAMS if p[0] == 0.0]
    else:
        plist = PARAMS
    done = False
    for p in plist:
        t = time.time()
        r = CB.cell(E1, E2, *p, s_fac=(0.6 if p[0] == 0.0 else None))
        r.update(y=[str(y1), str(y2)], secs=round(time.time() - t, 1))
        if r["nfail"] == 0:
            out.write(json.dumps(r) + "\n"); out.flush()
            print("PASS", r["y"], p, r["worst"], flush=True); done = True; break
    if not done:
        r["result"] = "FAIL"; out.write(json.dumps(r) + "\n"); out.flush()
        print("FAIL", r["y"], r["first_fail"], flush=True)
