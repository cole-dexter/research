"""Refine failing mode-B LEFT boxes (w <= 2.0 k-) by a 4x4 split (Claude, r19; replaces the ad-hoc v1 refinement)."""
import json, sys
import cert_modeB as MB, cert_layer as CL, rig_ray as RR
km = float(RR.KM.mid()); kp = float(MB.KP.mid())
ZB = 30.0
XGS = ((0.05, 200.0), (0.05, 400.0), (0.2, 200.0), (0.2, 100.0), (0.05, 100.0), (0.1, 100.0), (0.1, 200.0))
src = [json.loads(l) for l in open(f"cert_modeB_L_L{CL.L0}.jsonl")]
out = open(f"cert_modeB_L_L{CL.L0}_refine.jsonl", "w")
allok = True
for r in src:
    if r["ok"] or r["w"][0] >= 2.0 - 1e-9:
        continue
    w1b, w2b = r["w"][0] * km, r["w"][1] * km; g1b, g2b = r["gam"][0] * km, r["gam"][1] * km
    for i in range(4):
        for j in range(4):
            w1, w2 = w1b + (w2b - w1b) * i / 4, w1b + (w2b - w1b) * (i + 1) / 4
            g1, g2 = g1b + (g2b - g1b) * j / 4, g1b + (g2b - g1b) * (j + 1) / 4
            za = max(0.3, 1.5 * (w2 / (2 * kp)) ** 2)
            for (etak, Xg) in XGS:
                q = MB.half_B("L", w1, w2, za, etak * km, Xg, g1=g1, g2=g2, zb=ZB)
                q["gam"] = [g1 / km, g2 / km]; q["parent"] = [r["w"], r["gam"]]
                if q["ok"]:
                    break
            allok &= q["ok"]
            out.write(json.dumps(q) + "\n"); out.flush()
            if not q["ok"]:
                print("FAIL", q, flush=True)
print("refine", "ALL PASS" if allok else "SOME FAIL")
