"""
audit2/core.py -- independent re-implementation (ball arithmetic, python-flint/Arb).

Metric data, potentials, and a validated integrator for the complex tortoise flow
        dr/dsigma = sgn * exp(i theta(sigma)) f(r),   sigma = |s| >= 0,  r(0) = r_P,
(sgn = +1 right half-path s = sigma, sgn = -1 left half-path s = -sigma).

Enclosure method (written from scratch):
  * a-priori enclosure: square Bx of half-side rho around mid(r_k) with
        rad(r_k) + h * sup_{Bx} |f| <= rho        (|exp(i theta)| = 1, theta real)
    => the solution through any point of r_k stays in Bx for sigma in [sig_k, sig_k+h].
  * Taylor expansion of order N-1 at (sig_k, r_k) (ball coefficients), plus Lagrange remainder:
    the N-th Taylor coefficient evaluated on (sigma in [sig_k, sig_k+h], r in Bx) encloses
    r^{(N)}(xi)/N! for every intermediate point (componentwise mean value form).
  So for t in [0,h]:  r(sig_k+t) in sum_{j<N} a_j t^j + R_N t^N.
"""
from flint import arb, acb, ctx, acb_series, arb_series, fmpq

PREC_INT = 256      # precision for path integration
PREC_CHK = 96       # precision for inequality checks

ctx.prec = PREC_INT

# ---------------------------------------------------------------- exact data
Q_ = fmpq
RM, RP, RC, R0 = Q_(19, 20), Q_(1), Q_(2), Q_(-79, 20)
LAM3 = Q_(400, 4301)            # Lambda/3
MASS = Q_(6903, 8602)
QSQ = Q_(3002, 4301)
KM = Q_(20580, 1552661)
KP = Q_(9, 782)
KC = Q_(147, 2024)
ALPHA0 = Q_(3, 5) * KM


def _exact_selfcheck():
    # f(r) r^2 = r^2 - 2 M r + Q^2 - (Lambda/3) r^4  must equal -(Lam/3)(r-rm)(r-rp)(r-rc)(r-r0)
    for x in [Q_(0), Q_(1, 3), Q_(5, 7), Q_(3), Q_(-2), Q_(11, 5)]:
        lhs = x * x - 2 * MASS * x + QSQ - LAM3 * x ** 4
        rhs = -LAM3 * (x - RM) * (x - RP) * (x - RC) * (x - R0)
        assert lhs == rhs
    # surface gravities kappa_h = |f'(r_h)|/2,  f' = N'/r^2 at a root of N
    def Np(x):
        return -LAM3 * ((x - RP) * (x - RC) * (x - R0) + (x - RM) * (x - RC) * (x - R0)
                        + (x - RM) * (x - RP) * (x - R0) + (x - RM) * (x - RP) * (x - RC))
    assert abs(Np(RM) / RM ** 2) / 2 == KM
    assert abs(Np(RP) / RP ** 2) / 2 == KP and Np(RP) > 0
    assert abs(Np(RC) / RC ** 2) / 2 == KC and Np(RC) < 0


_exact_selfcheck()


def A(x):
    """exact conversion fmpq/int/float -> arb (floats are converted exactly)."""
    if isinstance(x, fmpq):
        return arb(x.p) / arb(x.q)
    return arb(x)


def consts():
    """ball constants at current precision"""
    d = {}
    disc = (9 * A(MASS) ** 2 - 8 * A(QSQ)).sqrt()
    d['rP'] = (3 * A(MASS) + disc) / 2
    d['rP2'] = (3 * A(MASS) - disc) / 2
    rP = d['rP']
    fP = f_real(rP)
    d['fP'] = fP
    d['Om2'] = fP / rP ** 2
    d['Om'] = d['Om2'].sqrt()
    d['lam'] = (fP * (2 - 3 * A(MASS) / rP)).sqrt() / rP     # Lyapunov exponent = 2 gamma_0
    d['km'] = A(KM); d['kp'] = A(KP); d['kc'] = A(KC); d['a0'] = A(ALPHA0)
    return d


# ---------------------------------------------------------------- functions
def f_real(r):
    return -A(LAM3) * (r - A(RM)) * (r - 1) * (r - 2) * (r - A(R0)) * _inv2(r)


def _inv2(r):
    i = 1 / r
    return i * i


def _inv3(r):
    i = 1 / r
    return i * i * i


def f_c(r):
    """f for acb or acb_series argument"""
    return -(r - acb(A(RM))) * (r - 1) * (r - 2) * (r - acb(A(R0))) * acb(A(LAM3)) * _inv2(r)


def fprime_c(r):
    # f = -c N / r^2 ;  f' = -c (N' r - 2 N)/r^3
    a, b = acb(A(RM)), acb(A(R0))
    x1, x2, x3, x4 = r - a, r - 1, r - 2, r - b
    N = x1 * x2 * x3 * x4
    Np = x2 * x3 * x4 + x1 * x3 * x4 + x1 * x2 * x4 + x1 * x2 * x3
    return -(Np * r - 2 * N) * acb(A(LAM3)) * _inv3(r)


def V0V1(r):
    """V0 = f/r^2, V1 = f f'/r  (acb)"""
    fr = f_c(r)
    return fr * _inv2(r), fr * fprime_c(r) / r


def Fq_plus(r):
    """f/(r - r_+)"""
    return -(r - acb(A(RM))) * (r - 2) * (r - acb(A(R0))) * acb(A(LAM3)) * _inv2(r)


def Fq_c(r):
    """f/(r - r_c)"""
    return -(r - acb(A(RM))) * (r - 1) * (r - acb(A(R0))) * acb(A(LAM3)) * _inv2(r)


def Fq_plus_prime(r):
    a, b = acb(A(RM)), acb(A(R0))
    x1, x3, x4 = r - a, r - 2, r - b
    N = x1 * x3 * x4
    Np = x3 * x4 + x1 * x4 + x1 * x3
    return -(Np * r - 2 * N) * acb(A(LAM3)) * _inv3(r)


def Fq_c_prime(r):
    a, b = acb(A(RM)), acb(A(R0))
    x1, x2, x4 = r - a, r - 1, r - b
    N = x1 * x2 * x4
    Np = x2 * x4 + x1 * x4 + x1 * x2
    return -(Np * r - 2 * N) * acb(A(LAM3)) * _inv3(r)


def square(center, half):
    """acb square of half-side `half` (arb, upper bound used) around center (arb or acb)"""
    h = arb(0, float(arb(half).upper()) * (1 + 1e-15) + 1e-300)
    c = acb(center)
    return acb(c.real + h, c.imag + h)


def lo(x):
    return x.lower()


def hi(x):
    return x.upper()


def finite(*xs):
    for x in xs:
        if not x.is_finite():
            return False
    return True


def hull(a, b):
    return a.union(b)


def interval(a, b):
    """arb containing [a,b]"""
    return arb(a).union(arb(b))


# ---------------------------------------------------------------- angle profiles
class Profile:
    """theta as a function of sigma=|s|: list of pieces (sig_a, sig_b, fn) with fn(S)->theta,
    fn uses only ring operations so that S may be arb or arb_series.  sig_b=None: infinity.
    All breakpoints are exact (dyadic floats or rationals)."""

    def __init__(self, pieces, extra_breaks=()):
        self.pieces = pieces
        self.breaks = sorted(set([float(p[0]) for p in pieces] + [float(b) for b in extra_breaks]))

    def piece_index(self, sig_float):
        for i, (a, b, fn) in enumerate(self.pieces):
            if b is None or sig_float < float(b):
                return i
        return len(self.pieces) - 1

    def theta(self, i, S):
        return self.pieces[i][2](S)

    def next_break(self, sig_float):
        for b in self.breaks:
            if b > sig_float:
                return b
        return None


def smoothstep_piece(sa, sb, th_a, th_b):
    """theta = th_a + (th_b-th_a)(3 z^2 - 2 z^3), z=(S-sa)/(sb-sa)  (th_a, th_b arb; sa,sb exact
    breakpoints, so that theta is exactly continuous at both ends)"""
    def fn(S):
        z = (S - A(sa)) / (A(sb) - A(sa))
        return th_a + (th_b - th_a) * (3 * z * z - 2 * z * z * z)
    return fn


def const_piece(th):
    def fn(S):
        return th + S * 0          # keeps the type/length of S (arb or arb_series)
    return fn


# ---------------------------------------------------------------- integrator
class Step:
    __slots__ = ('sig0', 'h', 'co', 'pi', 'eps')

    def eval(self, T):
        """enclosure of r(sig0 + t), t in T (arb, T subset [0,h])"""
        T = acb(T)
        acc = self.co[-1]
        for c in reversed(self.co[:-1]):
            acc = acc * T + c
        return acc + self.eps


def taylor_coeffs(prof, pi, sig, r, n, sgn):
    """Taylor coefficients a_0..a_{n-1} (in t = sigma - sig) of the solution through (sig, r);
    r acb ball: the result encloses the coefficients for every initial point in r.
    NOTE: python-flint truncates all series to ctx.cap terms (default 10); the cap is raised here
    and every series length is asserted, so that no coefficient is silently dropped."""
    oldcap = ctx.cap
    ctx.cap = n + 4
    try:
        S = arb_series([sig, 1], prec=n)
        th = prof.theta(pi, S)
        assert th.prec >= n, 'series truncated'
        co = list(th.coeffs())
        th_c = acb_series([acb(0, c) for c in co], prec=n)
        Efac = th_c.exp()
        assert Efac.prec >= n, 'series truncated'
        if sgn < 0:
            Efac = -Efac
        cur = [acb(r)]
        # fixed-point iteration: each pass fixes one more coefficient
        for k in range(1, n):
            rs = acb_series(cur, prec=k)
            rhs = Efac * f_c(rs)
            assert rhs.prec >= k, 'series truncated'
            rc = rhs.coeffs()
            assert len(rc) <= rhs.prec
            # coefficients not listed are exactly zero (the series is known to O(x^prec), prec >= k)
            rc = list(rc) + [acb(0)] * (k - len(rc))
            cur.append(rc[k - 1] / k)
        assert len(cur) == n
        return cur
    finally:
        ctx.cap = oldcap


def _taylor_f(m, K):
    """Taylor coefficients c_0..c_{K-1} of f at the point m (acb)"""
    oldcap = ctx.cap
    ctx.cap = K + 4
    try:
        ser = f_c(acb_series([acb(m), 1], prec=K))
        assert ser.prec >= K
        co = list(ser.coeffs())
        return co + [acb(0)] * (K - len(co))
    finally:
        ctx.cap = oldcap


def disc_bounds(m, b, K=10):
    """Rigorous bounds on the disc D(m,b), b < |m|/2, from the Taylor expansion of
        f(r) = 1 - 2M/r + Q^2/r^2 - (Lambda/3) r^2      (only singularity: r = 0)
    at m:  for k >= 3,  |c_k| <= 2M/|m|^{k+1} + Q^2 (k+1)/|m|^{k+2}.
    Returns (co, tail_f, tail_fp) with
        sup_{D(m,b)} |f - sum_{k<K} c_k d^k|        <= tail_f,
        sup_{D(m,b)} |f' - sum_{k<K-1} (k+1) c_{k+1} d^k| <= tail_fp     (d = r - m)."""
    assert K >= 4
    co = _taylor_f(m, K)
    am = abs(acb(m)).lower()
    b = arb(b)
    rho = b / am
    assert bool(rho < arb(6) / 10)
    twoM, Q2 = 2 * A(MASS), A(QSQ)
    # sum_{k>=K} rho^k <= rho^K/(1-rho);  sum_{k>=K} (k+1) rho^k <= (K+1) rho^K /(1 - rho (K+2)/(K+1))
    rK = arb(1)
    for _ in range(K):
        rK = rK * rho
    g1 = rK / (1 - rho)
    t2 = 1 - rho * (K + 2) / (K + 1)
    assert bool(t2 > 0)
    g2 = (K + 1) * rK / t2
    tail_f = twoM / am * g1 + Q2 / (am * am) * g2
    # f' tail: sum_{k>=K-1} (k+1)|c_{k+1}| b^k = (1/b) sum_{j>=K} j |c_j| b^j,
    #   j|c_j| b^j <= 2M/|m| * j rho^j + Q2/|m|^2 * j (j+1) rho^j
    t3 = 1 - rho * (K + 1) / K
    t4 = 1 - rho * (K + 2) / K
    assert bool(t3 > 0) and bool(t4 > 0)
    h1 = K * rK / t3                   # sum_{j>=K} j rho^j        (ratio (j+1)/j * rho <= (K+1)/K rho)
    h2 = K * (K + 1) * rK / t4         # sum_{j>=K} j(j+1) rho^j   (ratio (j+2)/j * rho <= (K+2)/K rho)
    tail_fp = (twoM / am * h1 + Q2 / (am * am) * h2) / b
    return co, tail_f, tail_fp


def sup_abs_f_disc(m, b, K=10):
    co, tf, _ = disc_bounds(m, b, K)
    b = arb(b)
    tot = tf
    bp = arb(1)
    for k in range(K):
        tot = tot + abs(co[k]).upper() * bp
        bp = bp * b
    return float(tot.upper()) * (1 + 1e-12)


def sup_re_e_fprime_disc(e, m, b, K=10):
    """upper bound of Re(e * f'(r)) over D(m,b)  (e acb)"""
    co, _, tfp = disc_bounds(m, b, K)
    b = arb(b)
    ae = abs(e).upper()
    tot = (e * co[1]).real.upper() + ae * tfp
    bp = b
    for k in range(1, K - 1):
        tot = tot + ae * (k + 1) * abs(co[k + 1]).upper() * bp
        bp = bp * b
    return float(tot.upper())


SING = [0.0, 0.95, 1.0, 2.0, -3.95]
import math as _m


def integrate(prof, sgn, r_init, stop_fn, N=32, qinv=6, hmax=1e9, sig_max=1e6, maxsteps=400000):
    """Validated integration of dr/dsigma = sgn e^{i theta(sigma)} f(r) from sigma=0, r=r_init, until
    stop_fn(sig_float, r_ball) is True (checked at step ends).

    One step from (sig_k, r_k) (r_k a ball with midpoint m and radius rad):
      * choose b > rad; M >= sup |f| on the disc D(m,b) (Taylor expansion of f at m with tail);
        kap = sup |Im theta(s)| on the complex square of half-side h_c around sig_k (theta is a
        polynomial on the current piece, hence entire);  require
              h_c * M * e^{kap} <= b - rad.
        Then (Picard/continuation argument) for every initial point in r_k the solution of the
        analytic ODE exists for complex |s - sig_k| <= h_c and satisfies |r(s) - m| <= b there.
      * Cauchy: its Taylor coefficients satisfy |a_j| <= b / h_c^j (j >= 1), so for real t in [0,h],
        h = h_c/qinv:   | r(sig_k+t) - sum_{j<N} a_j t^j | <= b q^N/(1-q) =: eps,  q = 1/qinv.
      * the a_j (j<N) are computed in ball arithmetic for the solution through the midpoint m; the
        dependence on the initial point is bounded through the (scalar) variational equation.
    """
    old = ctx.prec
    ctx.prec = PREC_INT
    q = 1.0 / qinv
    try:
        steps = []
        sig = 0.0               # exact dyadic float
        r = acb(r_init)
        # state: exact midpoint m and disc radius rad (float, rounded up); the current point lies in D(m, rad)
        m = r.mid()
        rad = float(r.rad().upper()) * (1 + 1e-12) + 1e-300
        while True:
            r = square(m, rad)
            if stop_fn(sig, r):
                break
            if len(steps) >= maxsteps or sig > sig_max:
                raise RuntimeError('integration did not terminate')
            pi = prof.piece_index(sig)
            nb = prof.next_break(sig)
            mf = complex(float(m.real), float(m.imag))
            dist = min(abs(mf - s_) for s_ in SING)
            best = None
            for frac in (0.2, 0.35, 0.5):
                b = frac * dist
                if b <= 2 * rad:
                    continue
                M = sup_abs_f_disc(m, b)
                if not (M == M) or M == float('inf') or M <= 0:
                    continue
                hc = (b - rad) / M * (1 - 1e-12)
                # theta on the complex square around sig of half-side hc
                Sbox = acb(arb(sig, hc * (1 + 1e-12)), arb(0, hc * (1 + 1e-12)))
                thb = acb(prof.theta(pi, Sbox))
                kap = float(abs(thb.imag).upper()) * (1 + 1e-12)
                if not (kap == kap) or kap == float('inf'):
                    continue
                hc2 = hc * _m.exp(-kap) * (1 - 1e-12)     # smaller disc: same kap bound still valid
                if best is None or hc2 > best[0]:
                    best = (hc2, b, M)
            if best is None:
                raise RuntimeError('no admissible step at sigma=%r rad=%r dist=%r mf=%r nsteps=%d' % (sig, rad, dist, mf, len(steps)))
            hc, b, Mbest = best
            hh = min(hc * q, hmax)
            if nb is not None and sig + hh >= nb - 1e-9 * max(1.0, abs(nb)) and nb - sig <= hc * q * 1.0000001:
                land = nb
            elif nb is not None and sig + hh >= nb:
                land = nb if nb - sig <= hc * q else sig + hh * 0.5
            else:
                land = sig + hh
            hex_ = arb(land) - arb(sig)                     # exact
            qeff = float(hex_.upper()) / hc * (1 + 1e-12)   # actual h/h_c  (< 1)
            assert 0 < qeff < 0.5 and land > sig
            eps = b * qeff ** N / (1 - qeff) * (1 + 1e-9)
            # Taylor polynomial of the solution through the (exact) midpoint m
            co = taylor_coeffs(prof, pi, arb(sig), acb(m), N, sgn)
            # dependence on the initial point r0 in D(m, rad): the flow map Phi_t is analytic in r0 with
            #   dPhi_t/dr0 = exp( int_0^t sgn e^{i theta} f'(Phi_tau(r0)) dtau ),   Phi_tau(r0) in D(m,b),
            # hence |Phi_t(r0) - Phi_t(m)| <= rad * exp(t*mu),  mu >= sup Re(sgn e^{i theta(S)} f'(box)).
            Sreal = arb(sig).union(arb(land))
            eth = (acb(0, 1) * acb(prof.theta(pi, Sreal))).exp()
            if sgn < 0:
                eth = -eth
            hf = float(hex_.upper())
            # for REAL t in [0,h] the solutions stay in D(m, rad + h*M) (|e^{i theta}| = 1, |f| <= M on D(m,b))
            b2 = (rad + hf * Mbest) * (1 + 1e-12)
            assert b2 <= b
            mu = sup_re_e_fprime_disc(eth, m, b2)
            if not (mu == mu) or abs(mu) == float('inf'):
                raise RuntimeError('non-finite variational bound %r %r %r %r %r' % (sig, mf, b, eth, b2))
            G0 = max(1.0, _m.exp(mu * hf)) * (1 + 1e-12)      # a-priori bound of |dPhi_t/dr0|, t in [0,h]
            # refined bound: Phi_tau(r0) lies in  P(tau) + D(eps + rad*G0)  (P = Taylor polynomial at m)
            # (sub-interval j: |Phi_tau - c_j| <= (h/(2 nsub)) M + eps + rad*G0,  c_j = P(mid of sub-interval),
            #  because |dPhi/dtau| = |f| <= M on D(m,b))
            nsub = 4
            tot = 0.0
            growth_max = 1.0
            for j in range(nsub):
                Tj = (hex_ * j / nsub).union(hex_ * (j + 1) / nsub)
                tm = acb(hex_ * (2 * j + 1) / (2 * nsub))
                cj = co[-1]
                for cc in reversed(co[:-1]):
                    cj = cj * tm + cc
                rhoj = (hf / (2 * nsub) * Mbest + eps + rad * G0 + float(cj.rad().upper())) * (1 + 1e-12)
                ej = (acb(0, 1) * acb(prof.theta(pi, arb(sig) + Tj))).exp()
                if sgn < 0:
                    ej = -ej
                muj = sup_re_e_fprime_disc(ej, cj.mid(), rhoj)
                if not (muj == muj) or abs(muj) == float('inf'):
                    muj = mu
                muj = min(muj, mu)
                tot += muj * (hf / nsub) + 1e-14
                growth_max = max(growth_max, _m.exp(tot) * (1 + 1e-12))
            growth_end = _m.exp(tot) * (1 + 1e-12)
            st = Step()
            st.sig0 = sig
            st.h = hex_
            st.co = co
            st.pi = pi
            st.eps = square(arb(0), arb((eps + rad * growth_max) * (1 + 1e-12)))
            steps.append(st)
            acc = co[-1]
            for cc in reversed(co[:-1]):
                acc = acc * acb(hex_) + cc
            # new state: centre = midpoint of P(h), radius = its ball radius + eps + rad*growth
            rad = (float(acc.rad().upper()) + eps + rad * growth_end) * (1 + 1e-12) + 1e-300
            m = acc.mid()
            sig = land
        return steps, sig, square(m, rad)
    finally:
        ctx.prec = old


# ---------------------------------------------------------------- generic adaptive checks
def check_on_step(st, fn, max_depth=40, init_split=1, stats=None):
    """fn(pi, Sig(arb), R(acb)) -> True if the inequality is verified on the sub-interval.
    Adaptive bisection in t.  Returns (ok, failing_interval or None)."""
    h = st.h
    stack = []
    for j in range(init_split):
        stack.append((h * j / init_split, h * (j + 1) / init_split, 0))
    while stack:
        a, b, d = stack.pop()
        T = a.union(b)
        R = st.eval(T)
        if stats is not None:
            stats[0] += 1
        if fn(st.pi, arb(st.sig0) + T, R):
            continue
        if d >= max_depth:
            return False, (float(st.sig0) + float(a.mid()), float(st.sig0) + float(b.mid()))
        m = (a + b) / 2
        m = arb(m.mid())
        stack.append((a, m, d + 1))
        stack.append((m, b, d + 1))
    return True, None


def check_path(steps, fn, max_depth=40, stats=None, init_split=1):
    for st in steps:
        ok, where = check_on_step(st, fn, max_depth, init_split, stats)
        if not ok:
            return False, where
    return True, None


def sup_on_path(steps, val_fn, tol):
    """rigorous enclosure [lower, upper] of sup over the path of val_fn(pi, Sig, R) (an arb):
    upper = max of upper bounds over a partition, lower = max of lower bounds at points."""
    best_lo = None
    items = []
    for st in steps:
        items.append((st, arb(0), st.h))
    upper = None
    # first pass: point values for lower bound
    for st, a, b in items:
        v = val_fn(st.pi, arb(st.sig0) + a, st.eval(a))
        l = v.lower()
        if best_lo is None or l > best_lo:
            best_lo = l
    work = items
    final_up = None
    while work:
        nxt = []
        for st, a, b in work:
            T = a.union(b)
            v = val_fn(st.pi, arb(st.sig0) + T, st.eval(T))
            if not v.is_finite():
                raise RuntimeError('non-finite')
            u = v.upper()
            if u <= best_lo + tol:
                if final_up is None or u > final_up:
                    final_up = u
                continue
            m = arb(((a + b) / 2).mid())
            vm = val_fn(st.pi, arb(st.sig0) + m, st.eval(m))
            if vm.lower() > best_lo:
                best_lo = vm.lower()
            if float((b - a).upper()) < 1e-12:
                raise RuntimeError('sup: no convergence')
            nxt.append((st, a, m))
            nxt.append((st, m, b))
        work = nxt
    if final_up is None or final_up < best_lo:
        final_up = best_lo
    return best_lo, final_up


# ---------------------------------------------------------------- geometry: C-VI'
def in_U(R):
    """ball R inside C minus ((-inf,1] u [2,inf)) : either Im R excludes 0, or 1 < Re R < 2."""
    im, re = R.imag, R.real
    if im > 0 or im < 0:
        return True
    return bool(re > 1) and bool(re < 2)


def in_disc(R, center, radius):
    return bool(abs(R - acb(A(center))) < A(radius))


def slit_check(steps, hor_center, D_radius, tail_radius, nsub=4):
    """C-VI' on the tube: there is an index k such that all tube pieces before k lie in U and all
    pieces from k on lie in D(hor_center, D_radius); the final point lies in the tail disc.
    Returns (ok, info)."""
    pieces = []
    for st in steps:
        for j in range(nsub):
            T = (st.h * j / nsub).union(st.h * (j + 1) / nsub)
            pieces.append(st.eval(T))
    inU = [in_U(R) for R in pieces]
    inD = [in_disc(R, hor_center, D_radius) for R in pieces]
    n = len(pieces)
    # largest prefix in U
    k = 0
    while k < n and inU[k]:
        k += 1
    # need all pieces j >= k' in D for some k' <= k ; take smallest k' with suffix in D
    kp = n
    while kp > 0 and inD[kp - 1]:
        kp -= 1
    ok = kp <= k
    last = steps[-1].eval(steps[-1].h)
    in_tail = in_disc(last, hor_center, tail_radius)
    maxdist = max(float(abs(R - acb(A(hor_center))).upper()) for R in pieces[kp:]) if kp < n else 0.0
    return ok and in_tail, dict(prefix_in_U=k, suffix_in_D_from=kp, npieces=n, in_tail=in_tail,
                                max_dist_in_D_part=maxdist)
