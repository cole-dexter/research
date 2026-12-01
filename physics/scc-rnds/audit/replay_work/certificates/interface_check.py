"""Rigorous check (Arb) of the certificate interfaces stated in E (r19, after the statement-only re-proof):
(1) the top bent cell's certified E-ball reaches E_I = (513/500)^2 Omega^2 (C-I threshold, exact y, Arb Omega^2);
(2) the lowest bent cell reaches below E(89/250) and the top mode-C cells reach above it;
(3) consecutive bent cells and consecutive mode-C cells overlap (as balls, as built by cert_bent.cell / cert_modeC.half_cell);
(4) the lowest mode-C cells reach below the dispatch thresholds y = 7/400 (L) and 3/50 (R)."""
import json
from flint import arb
import cert_bent as CB
OM2 = CB.OM2
def Eball(E1, E2):                       # exactly as in cert_bent.cell / cert_modeC.half_cell
    return arb((E1 + E2) / 2, (E2 - E1) / 2 * 1.0000001)
Ey = lambda num, den: arb(num) ** 2 / arb(den) ** 2 * OM2
ok = True
bent = [json.loads(l) for l in open("cert_bent_cells_L110.jsonl")]
balls = sorted([Eball(float(d["E"][0]), float(d["E"][1])) for d in bent], key=lambda b: float(b.mid()))
top, bot = balls[-1], balls[0]
c1 = bool(top.upper() > Ey(513, 500).upper()); print("(1) bent top reaches C-I threshold:", c1, (top.upper() - Ey(513, 500).upper()).str(5)); ok &= c1
c2 = bool(bot.lower() < Ey(89, 250).lower()); print("(2a) bent bottom below E(89/250):", c2); ok &= c2
gaps = [i for i in range(len(balls) - 1) if not (balls[i].upper() >= balls[i + 1].lower())]
print("(3a) bent consecutive overlaps, gaps:", gaps); ok &= not gaps
mc = [json.loads(l) for l in open("cert_modeC_cells_L110.jsonl")]
for side, thr in (("L", (7, 400)), ("R", (3, 50))):
    cs = [d for d in mc if d["side"] == side and d.get("ok")]
    bl = sorted([Eball(d["y"][0] ** 2 * float(OM2.mid()) if False else None, None) if False else None for d in []], key=lambda b: 0)
    # mode-C E endpoints as computed by cert_modeC_drive: E = (y*Om)^2 with the float Om from t3_rl
    from t3_rl import Om
    bl = sorted([Eball((d["y"][0] * Om) ** 2, (d["y"][1] * Om) ** 2) for d in cs], key=lambda b: float(b.mid()))
    g = [i for i in range(len(bl) - 1) if not (bl[i].upper() >= bl[i + 1].lower())]
    lowok = bool(bl[0].lower() < Ey(*thr).lower()); topok = bool(bl[-1].upper() > Ey(89, 250).upper())
    print(f"mode C {side}: cells {len(bl)}, gaps {g}, lowest below y={thr[0]}/{thr[1]}: {lowok}, top above y=89/250: {topok}")
    ok &= (not g) and lowok and topok
print("INTERFACES", "ALL PASS" if ok else "FAIL")
