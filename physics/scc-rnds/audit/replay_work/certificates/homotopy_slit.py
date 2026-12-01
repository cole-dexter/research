"""C-VI' (Claude, r19, after K1 + K2-P1): slit-domain continuation criterion, replacing the winding-number test.

U := C \\ ((-inf, r+] u [rc, +inf)) is simply connected (its complement on the Riemann sphere is connected through infinity),
contains the real exterior (r+, rc) and no singular point of the radial ODE (all of r0 < 0 < r- < r+ < rc lie on the slits).
D_+ := open disc D(r+, R_+), R_+ = r+ - r- = 1/20;  D_c := D(rc, R_c), R_c = rc - r+ = 1. Each contains exactly one singular point.

Criterion for a half path P (starting at r_ph, ending at the horizon r_h in {r+, rc}), given as a chain of ball enclosures
b_0, b_1, ... (consecutive balls share a path point) followed by a final tail disc T = D(r_h, rad):
  there is k with  b_j subset U for j < k,  b_j subset D_h for j >= k,  T subset D_h,  and the TAIL LEMMA holds on T
  (Re(e^{i theta} f(r)/(r - r_h)) has the sign that makes |r - r_h| strictly decrease towards the end, theta = tail angle),
  so the remaining path stays in T and tends to r_h.
Consequence (proof in MAIN_THEOREM sec. 4, C4'): with p = first point of b_k (in U n D_h) and a real q in (r+, rc) n D_h, the loop
  P[r_ph -> p] . sigma(p -> q inside U n D_h) . [q -> r_ph] lies in U, hence is null-homotopic in C \\ Sing; the rest of P
  together with sigma^{-1} lies in the punctured disc D_h \\ {r_h}, where the outgoing Frobenius solution line is invariant under
  the local monodromy. So the continued outgoing solution along P is the physical one, up to a nonzero constant.
(U n D_h is a disc minus a radial slit: simply connected, so sigma is unique up to homotopy.)
Checked here, for every path actually used in COVERAGE v1 (L0 = 110): the 3pi/8 ray (C5a and C-I), all distinct bent parameter
sets in cert_bent_cells_L110.jsonl, and every mode-C cell in cert_modeC_cells_L110.jsonl. Layer and mode-B paths are handled
analytically (MAIN sec. 6)."""
import json, math, sys, time
from flint import acb, arb, ctx
import rig_ray as RR
import rig_path2 as RP2

ctx.prec = 128
RPl, RCl = arb(RR.RP), arb(RR.RC)
R_PLUS = arb(1) / 20
R_C = arb(1)


def in_U(b):
    if b.imag.lower() > 0 or b.imag.upper() < 0:
        return True
    return bool(b.real.lower() > RPl and b.real.upper() < RCl)


def in_disc(b, hz, R):
    return bool((b - hz).abs_upper() < R)


def check_chain(balls, hz, Rh, tail_disc):
    """balls: list of acb balls in path order from r_ph. Returns (ok, k, info)."""
    inD = [in_disc(b, hz, Rh) for b in balls]
    k = len(balls)
    while k > 0 and inD[k - 1]:
        k -= 1
    badU = [j for j in range(k) if not in_U(balls[j])]
    tail_ok = bool(arb(tail_disc[1]) < Rh)   # tail disc is centred at the horizon by construction
    maxd = max(float((b - hz).abs_upper()) for b in balls[k:]) if k < len(balls) else None
    return (len(badU) == 0 and tail_ok), dict(n=len(balls), k=k, badU=len(badU), first_bad=(balls[badU[0]].str(5) if badU else None),
                                              max_dist_in_disc=maxd)


def ray_balls(direction, nsub=16):
    tube, tail = RR.ray_tube(3 * arb.pi() / 8, direction)
    balls = [b for e in tube for b in RR.sub_balls(e, nsub)]
    return balls, tail


def path_balls(pieces, direction, hz, rad, nsub=16, s_stop=4000, max_steps=20000):
    steps, fin = RP2.path_tube(pieces, direction, s_stop, horizon_disc=(hz, rad), max_steps=max_steps)
    assert fin[3], "did not reach horizon disc"
    # last s-interval touched by the tube before the tail disc takes over (theta must be constant from here on)
    s_last = max(abs(float(S.lower())) for st in steps[-1:] for (S, R) in RP2.sub_eval(st, nsub))
    s_first_tail = abs(fin[2])          # exact arb (v2: rigorous comparison, K2-P1r2)
    return [R for st in steps for (S, R) in RP2.sub_eval(st, nsub)], s_first_tail


def main():
    out = {}
    allok = True
    # 1. the 3pi/8 ray
    for direction, hz, Rh in ((-1, acb(RR.RP), R_PLUS), (1, acb(RR.RC), R_C)):
        balls, tail = ray_balls(direction)
        ok_t, val = RR.tail_lemma(tail[0], tail[1], 3 * arb.pi() / 8, direction)
        ok, info = check_chain(balls, hz, Rh, (tail[0], tail[1]))
        info.update(tail_lemma=bool(ok_t), tail_val=[float(val.lower()), float(val.upper())], tail_rad=str(tail[1]))
        out[f"ray_3pi8_dir{direction}"] = dict(ok=bool(ok and ok_t), **info)
        allok &= bool(ok and ok_t)
        print("ray", direction, out[f"ray_3pi8_dir{direction}"], flush=True)
    # 2. bent parameter sets (passing cells at L0 = 110)
    params = set()
    for l in open("cert_bent_cells_L110.jsonl"):
        d = json.loads(l)
        if d.get("nfail") == 0:
            p = d["params"]; params.add((p["dc"], p["d_out"], p["s0"], p["w"]))
    for (dc, d_out, s0, w) in sorted(params):
        pieces = RP2.bent_pieces(dc, d_out, s0, w)
        th_tail = math.pi / 4 + d_out
        for direction, hz, rad, Rh in ((-1, RR.RP, 0.01, R_PLUS), (1, RR.RC, 0.02, R_C)):
            t = time.time()
            balls, s_tail = path_balls(pieces, direction, hz, rad)
            const_ok = bool(s_tail > arb(s0) + arb(w))      # tail disc entered where theta = pi/4 + d_out is already constant
            ok_t, val = RR.tail_lemma(hz, rad, arb.pi() / 4 + arb(d_out), direction)
            ok, info = check_chain(balls, acb(hz), Rh, (hz, rad))
            key = f"bent_{dc}_{d_out}_{s0}_{w}_dir{direction}"
            out[key] = dict(ok=bool(ok and ok_t and const_ok), tail_lemma=bool(ok_t), tail_val=[float(val.lower()), float(val.upper())],
                            s_tail=float(s_tail.mid()), theta_const_from=s0 + w, secs=round(time.time() - t, 1), **info)
            allok &= bool(ok and ok_t and const_ok)
            print(key, out[key], flush=True)
    # 3. mode C cells (each cell separately: rho_t depends on the cell)
    import cert_modeC as MC
    for i, l in enumerate(open("cert_modeC_cells_L110.jsonl")):
        d = json.loads(l)
        if not d.get("ok"):
            continue
        side = d["side"]; p = d["params"]
        pieces = MC.half_pieces(side, p["sd"], p["ramp"], p["th_inf"])
        hz = RR.RP if side == "L" else RR.RC
        direction = -1 if side == "L" else 1
        Rh = R_PLUS if side == "L" else R_C
        rho_t = d["rho_t"]
        t = time.time()
        balls, s_tail = path_balls(pieces, direction, hz, rho_t, s_stop=1e6, max_steps=60000)
        const_ok = bool(s_tail > arb(p["sd"]) + arb(p["ramp"]))
        ok_t, val = RR.tail_lemma(hz, rho_t, arb(p["th_inf"]), direction)
        ok, info = check_chain(balls, acb(hz), Rh, (hz, rho_t))
        key = f"modeC_{i}_{side}_y{d['y'][0]:.6f}"
        out[key] = dict(ok=bool(ok and ok_t and const_ok), tail_lemma=bool(ok_t), tail_val=[float(val.lower()), float(val.upper())],
                        s_tail=float(s_tail.mid()), theta_const_from=p["sd"] + p["ramp"], secs=round(time.time() - t, 1), **info)
        allok &= bool(ok and ok_t and const_ok)
        print(key, out[key], flush=True)
    out["ALL"] = bool(allok)
    json.dump(out, open("homotopy_slit_L110.json", "w"), indent=1)
    print("SLIT CRITERION", "ALL PASS" if allok else "FAIL")


if __name__ == "__main__":
    main()
