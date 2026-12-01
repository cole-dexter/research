"""Operator-side exact-rational coverage-geometry check for LD, l = 0..9 (Claude, r19 phase 3).
For each l: every passing 'cover' record's disc D((cx,cy), eps) contains its rect (eps^2 >= half-diagonal^2, centre = rect centre);
the union of the passing rects (plus, for l = 0, the square [0,1/5]x[-3/10,0], which lies in the passing Rouche disc D(0,2/5):
corner distance^2 = 13/100 < 4/25) covers [0, R_l] x [-3/5, 0], checked by coordinate compression in exact fractions.
Also reports which code hashes the used records carry, and any failing block_done markers."""
import json, math, sys
from fractions import Fraction as F
from collections import Counter

P5 = json.load(open("R_l_P5.json"))


def R_cover(ell):
    r = 1.15 * P5[str(ell)] + 4
    return F(math.ceil(r / 0.4) * 2, 5)


def check(ell):
    R = R_cover(ell)
    rects = []; shas = Counter(); bad_disc = 0; rouche = None; bd_fail = 0; bd = 0
    for line in open(f"ld_out/l{ell}.jsonl"):
        d = json.loads(line)
        if d["kind"] == "rouche":
            rouche = d
        if d["kind"] == "block_done":
            bd += 1; bd_fail += (not d["pass"])
        if d["kind"] == "cover" and d.get("pass"):
            x0, x1, y0, y1 = (F(v) for v in d["rect"])
            cx, cy, eps = F(d["cx"]), F(d["cy"]), F(d["eps"])
            ok = cx == (x0 + x1) / 2 and cy == (y0 + y1) / 2 and eps * eps >= ((x1 - x0) / 2) ** 2 + ((y1 - y0) / 2) ** 2
            bad_disc += (not ok)
            rects.append((x0, x1, y0, y1)); shas[d["code_sha256"][:12]] += 1
    if ell == 0:
        assert rouche is not None and rouche["pass"] and F(rouche["eps"]) == F(2, 5)
        assert F(1, 5) ** 2 + F(3, 10) ** 2 < F(2, 5) ** 2
        rects.append((F(0), F(1, 5), F(-3, 10), F(0)))
    xs = sorted(set([F(0), R] + [r[0] for r in rects] + [r[1] for r in rects]))
    ys = sorted(set([F(-3, 5), F(0)] + [r[2] for r in rects] + [r[3] for r in rects]))
    xs = [x for x in xs if 0 <= x <= R]; ys = [y for y in ys if F(-3, 5) <= y <= 0]
    holes = []
    for i in range(len(xs) - 1):
        for j in range(len(ys) - 1):
            mx, my = (xs[i] + xs[i + 1]) / 2, (ys[j] + ys[j + 1]) / 2
            if not any(r[0] <= xs[i] and xs[i + 1] <= r[1] and r[2] <= ys[j] and ys[j + 1] <= r[3] for r in rects):
                holes.append((str(xs[i]), str(xs[i + 1]), str(ys[j]), str(ys[j + 1])))
    return dict(ell=ell, R=str(R), n_pass=len(rects), bad_disc=bad_disc, holes=len(holes), first_hole=holes[:1],
                block_done=bd, block_done_fail=bd_fail, shas=dict(shas))


if __name__ == "__main__":
    allok = True; res = []
    for ell in range(10):
        r = check(ell); res.append(r)
        ok = r["bad_disc"] == 0 and r["holes"] == 0
        allok &= ok
        print(r, "OK" if ok else "FAIL", flush=True)
    json.dump(dict(results=res, ALL=allok), open("ld_cover_check.json", "w"), indent=1)
    print("LD COVERAGE l=0..9:", "ALL PASS" if allok else "FAIL")
