"""Validated non-autonomous RL paths  dr/ds = e^{i theta(s)} f(r),  r(0) = r_ph,  theta piecewise polynomial in s (C^1)
(Claude, r19 phase 3). Generalises rig_ray (constant theta).

theta is given as a list of pieces [(a, b, coeffs)] with theta(s) = sum_j coeffs[j] (s - a)^j on [a, b] (coeffs are arb, so
pi/4 etc. are balls; the path is the one defined by the exact theta). Steps never straddle a breakpoint.

Rigour per step (centre c exact, uncertainty radius r0, start s_k, length t, complex Picard radius h > t):
  on |tau| <= h:  |e^{i theta(s_k + tau)}| <= exp(sum_{j>=1} |theta_j(s_k)| h^j) =: Eh   (theta re-expanded at s_k)
  if h * Eh * sup_{D(c, rho)} |f| <= rho - r0 then all trajectories from the r0-ball stay in D(c, rho) for |tau| <= h,
  Taylor coefficients of r - c (from the exact centre) satisfy |a_j| <= rho/h^j, truncation after degree N on [0,t] is
  <= rho (t/h)^{N+1}/(1 - t/h);
  initial uncertainty: |dr(tau)| <= r0 exp(tau * sup_{encl} Re(e^{i theta} f'(r)))   (one-sided Lipschitz, Groenwall).
Stored per step: (s_k, t, coefficients a_j of r(s_k + tau), uniform error errw on [0, t]).
"""
import math
from flint import acb, arb, acb_series, ctx
import rig_ray as RR

ctx.prec = 128


def ipow(x, n):
    """x**n by repeated multiplication (python-flint arb ** int is loose / nan for balls containing 0)."""
    out = x * 0 + 1
    for _ in range(n):
        out = out * x
    return out
ctx.cap = 80


def piece_for(pieces, s, direction):
    """index of the piece the path ENTERS from the exact point s when moving in `direction` (one-sided, exact arb compare):
    direction +1: a <= s < b ; direction -1: a < s <= b.  (v2 fix after K2-P3/P5: v1 took the first closed piece.)"""
    assert s.rad() == 0, "s must be exact"
    for idx, (a, b, co) in enumerate(pieces):
        ok = (a <= s and s < b) if direction > 0 else (a < s and s <= b)
        if ok:
            return idx
    raise ValueError("s outside theta pieces")


def theta_poly_at(pieces, s, direction):
    """(piece index, coefficients of the entered piece re-expanded at the exact point s)."""
    idx = piece_for(pieces, s, direction)
    a, b, co = pieces[idx]
    n = len(co)
    d = s - a
    out = []
    for k in range(n):
        v = arb(0)
        for j in range(k, n):
            v += co[j] * arb(math.comb(j, k)) * ipow(d, j - k)
        out.append(v)
    return idx, out


def taylor_coeffs_na(c, thc, N):
    """r(tau) with dr/dtau = exp(i theta(tau)) f(r), theta(tau) = sum thc_j tau^j."""
    P = N + 3
    th = acb_series([acb(x) for x in thc], prec=P)
    E = (th * acb(0, 1)).exp()
    r = acb_series([c], prec=P)
    for _ in range(N + 3):
        rr = r
        fr = 1 - 2 * RR.M / rr + RR.Q2 / (rr * rr) - RR.LAM * rr * rr / 3
        r = acb_series([c], prec=P) + (fr * E).integral()
    co = r.coeffs()
    return [co[j] if j < len(co) else acb(0) for j in range(N + 1)]


def step_na(c, r0, s_k, t_max, pieces, direction, rho, N=24, frac=0.5):
    """one step from state (c exact, r0) at the exact point s_k, moving in direction (+1/-1) in s, with exact length
    t <= t_max (t_max = exact distance to the end of the entered piece, or to s_stop). Returns (t, a, errw, new_state)."""
    # theta along the step as a function of tau >= 0: s = s_k + direction*tau
    idx, thc = theta_poly_at(pieces, s_k, direction)
    pa, pb, _ = pieces[idx]
    if direction < 0:
        thc = [x * (-1) ** j for j, x in enumerate(thc)]   # theta(s_k - tau)
    # dx/dtau = direction * e^{i theta}:  multiply e^{i theta} by -1 = e^{i pi} for direction -1
    if direction < 0:
        thc = [thc[0] + arb.pi()] + thc[1:]
    D = RR.disc(c, rho)
    Mf = (RR.f(c).abs_upper() + RR.fp_c(D).abs_upper() * rho).upper()
    room = rho - r0
    assert room > 0
    h = arb((room / Mf).lower())
    picard_ok = False
    for _ in range(60):
        Eh = sum((abs(thc[j]) * ipow(h, j) for j in range(1, len(thc))), arb(0)).exp().upper()
        if (h * Eh * Mf).upper() <= room:
            picard_ok = True
            break
        h = arb((h * 0.8).lower())
    assert picard_ok, "Picard condition not met"
    tl = (h * frac).lower()
    tf = float(tl)
    while arb(tf) > tl:                # a double <= h*frac, so that sums of step lengths stay exact at 128 bits
        tf = math.nextafter(tf, 0.0)
    t = arb(tf)
    if not (t < t_max):
        t = t_max                      # land exactly on the breakpoint / stop point
    assert t.rad() == 0 and t > 0 and t <= t_max and t < h
    # the whole real step lies in the entered piece
    s_end = s_k + direction * t
    assert s_end.rad() == 0
    assert (pa <= s_k and s_end <= pb) if direction > 0 else (pa <= s_end and s_k <= pb)
    a = taylor_coeffs_na(c, thc, N)
    q = t / h
    tail = (rho * q ** (N + 1) / (1 - q)).upper()
    T = acb(arb(t.mid() / 2, (t / 2).upper() * 1.0000001))
    poly = acb(0)
    for j in range(N, -1, -1):
        poly = poly * T + a[j]
    crude = (tail + r0 * 4).upper()          # provisional, refined below
    encl = poly + acb(arb(0, crude), arb(0, crude))
    # one-sided Lipschitz over the enclosure and the step's theta range
    thT = sum((acb(thc[j]) * T ** j for j in range(len(thc))), acb(0))
    lip = (thT * acb(0, 1)).exp() * RR.fp_c(encl)
    lipr = lip.real.upper()
    G = (t * (lipr if lipr > 0 else arb(0))).exp().upper()
    if G > 4:
        raise RuntimeError("Lipschitz factor too large; reduce step")
    errw = (tail + r0 * G).upper()
    pe = acb(0)
    for j in range(N, -1, -1):
        pe = pe * acb(t) + a[j]
    Gend = (t * lipr).exp().upper()
    erre = (tail + r0 * Gend).upper()
    pc = acb(pe.mid())
    new = (pc, (erre + (pe - pc).abs_upper()).upper())
    return t, a, errw, new


def path_tube(pieces, direction, s_stop, rho_rel=0.25, rho_max=0.05, N=24, max_steps=20000, horizon_disc=None):
    """integrate from r_ph at s=0 in the given direction until |s| = s_stop or the state enters horizon_disc=(h, rad).
    Breakpoints of theta are respected. Returns list of steps (s_k, t, a, errw, direction) and the final state."""
    rph = (3 * RR.M + (9 * RR.M * RR.M - 8 * RR.Q2).sqrt()) / 2
    c, r0 = acb(rph.mid()), (rph - arb(rph.mid())).abs_upper()
    s = arb(0)
    s_stop_a = arb(s_stop)
    steps = []
    for k in range(max_steps):
        if not (abs(s) < s_stop_a):
            break
        idx = piece_for(pieces, s, direction)
        pa, pb, _ = pieces[idx]
        dist = (pb - s) if direction > 0 else (s - pa)          # exact distance to the end of the entered piece
        rem = s_stop_a - abs(s)
        tmax = dist if dist < rem else rem
        assert tmax.rad() == 0 and tmax > 0
        dsing = min(float(abs(c - RR.RM).lower()), float(abs(c - RR.RP).lower()), float(abs(c - RR.RC).lower()), float(abs(c).lower())) - float(r0.upper())
        rho = arb(min(rho_rel * dsing, rho_max))
        t, a, errw, new = step_na(c, r0, s, tmax, pieces, direction, rho, N=N)
        steps.append((s, t, a, errw, direction))
        s = s + direction * t
        assert s.rad() == 0
        c, r0 = new
        if horizon_disc is not None:
            hz, rad = horizon_disc
            if float((abs(c - hz) + r0).upper()) <= rad * 0.999:
                return steps, (c, r0, s, True)
    return steps, (c, r0, s, False)


def sub_eval(step, nsub):
    """for each sub-interval of a step: (s-interval as arb, r-ball)."""
    s_k, t, a, errw, direction = step
    out = []
    for k in range(nsub):
        lo = t * k / nsub; hi = t * (k + 1) / nsub
        T = acb(arb((lo + hi).mid() / 2, ((hi - lo) / 2).upper() * 1.0000001))
        p = acb(0)
        for j in range(len(a) - 1, -1, -1):
            p = p * T + a[j]
        sint = s_k + direction * arb((lo + hi).mid() / 2, ((hi - lo) / 2).upper() * 1.0000001)
        out.append((sint, p + acb(arb(0, errw), arb(0, errw))))
    return out


def theta_eval(pieces, S):
    """theta(S), theta'(S) for an arb interval S: union over all pieces overlapping S, each evaluated on the exact clipped
    interval [max(lo, a), min(hi, b)] (v3 after K2-P35r2: all endpoint arithmetic in exact arb, no doubles)."""
    res = None
    lo, hi = S.lower(), S.upper()             # exact arb endpoints
    for (a, b, co) in pieces:
        al, bu = a.lower(), b.upper()
        if hi < al or lo > bu:
            continue
        cl = lo if lo > al else al
        ch = hi if hi < bu else bu
        Sc = cl.union(ch)                     # ball containing [cl, ch]
        d = Sc - a
        th = sum((co[j] * ipow(d, j) for j in range(len(co))), arb(0))
        dth = sum((co[j] * j * ipow(d, j - 1) for j in range(1, len(co))), arb(0))
        res = (th, dth) if res is None else (res[0].union(th), res[1].union(dth))
    if res is None:
        raise ValueError("S outside theta pieces")
    return res


def bent_pieces(dc, d_out, s0, w, s_far=4000):
    """theta = pi/4 + delta(s): delta = dc on |s|<=s0, smoothstep to d_out on s0<=|s|<=s0+w, d_out beyond. C^1."""
    p4 = arb.pi() / 4
    dc, d_out, s0, w = arb(dc), arb(d_out), arb(s0), arb(w)
    D = d_out - dc
    # right ramp: delta = dc + D (3 z^2 - 2 z^3), z = (s - s0)/w
    right = [p4 + dc, arb(0), 3 * D / (w * w), -2 * D / (w * w * w)]
    # left ramp on [-(s0+w), -s0]: z = (-s - s0)/w = (s_l - s)/w with s_l = -s0; expand in (s - a), a = -(s0+w): z = 1 - (s-a)/w
    # delta = dc + D (3 (1-v)^2 - 2 (1-v)^3), v = (s-a)/w  ->  = dc + D (1 - 3 v^2 + 2 v^3)
    left = [p4 + dc + D, arb(0), -3 * D / (w * w), 2 * D / (w * w * w)]
    return [(-arb(s_far), -(s0 + w), [p4 + d_out]),
            (-(s0 + w), -s0, left),
            (-s0, s0, [p4 + dc]),
            (s0, s0 + w, right),
            (s0 + w, arb(s_far), [p4 + d_out])]
