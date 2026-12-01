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
    return -A(LAM3) * (r - A(RM)) * (r - 1) * (r - 2) * (r - A(R0)) / (r * r)


def f_c(r):
    """f for acb or acb_series argument"""
    return -(r - acb(A(RM))) * (r - 1) * (r - 2) * (r - acb(A(R0))) * acb(A(LAM3)) / (r * r)


def fprime_c(r):
    # f = -c N / r^2 ;  f' = -c (N' r - 2 N)/r^3
    a, b = acb(A(RM)), acb(A(R0))
    x1, x2, x3, x4 = r - a, r - 1, r - 2, r - b
    N = x1 * x2 * x3 * x4
    Np = x2 * x3 * x4 + x1 * x3 * x4 + x1 * x2 * x4 + x1 * x2 * x3
    return -(Np * r - 2 * N) * acb(A(LAM3)) / (r * r * r)


def V0V1(r):
    """V0 = f/r^2, V1 = f f'/r  (acb)"""
    fr = f_c(r)
    return fr / (r * r), fr * fprime_c(r) / r


def Fq_plus(r):
    """f/(r - r_+)"""
    return -(r - acb(A(RM))) * (r - 2) * (r - acb(A(R0))) * acb(A(LAM3)) / (r * r)


def Fq_c(r):
    """f/(r - r_c)"""
    return -(r - acb(A(RM))) * (r - 1) * (r - acb(A(R0))) * acb(A(LAM3)) / (r * r)


def Fq_plus_prime(r):
    a, b = acb(A(RM)), acb(A(R0))
    x1, x3, x4 = r - a, r - 2, r - b
    N = x1 * x3 * x4
    Np = x3 * x4 + x1 * x4 + x1 * x3
    return -(Np * r - 2 * N) * acb(A(LAM3)) / (r * r * r)


def Fq_c_prime(r):
    a, b = acb(A(RM)), acb(A(R0))
    x1, x2, x4 = r - a, r - 1, r - b
    N = x1 * x2 * x4
    Np = x2 * x4 + x1 * x4 + x1 * x2
    return -(Np * r - 2 * N) * acb(A(LAM3)) / (r * r * r)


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
    __slots__ = ('sig0', 'h', 'co', 'pi', 'box')

    def eval(self, T):
        """enclosure of r(sig0 + t), t in T (arb, T subset [0,h])"""
        T = acb(T)
        acc = self.co[-1]
        for c in reversed(self.co[:-1]):
            acc = acc * T + c
        return acc


def taylor_coeffs(prof, pi, sig, r, n, sgn):
    """Taylor coefficients a_0..a_{n-1} of solution through (sig, r); sig arb (possibly wide),
    r acb (possibly wide).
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


def integrate(prof, sgn, r_init, stop_fn, N=18, tol=1e-40, h0=0.5, hmax=4.0, sig_max=1e5,
              maxsteps=200000):
    """Integrate from sigma=0, r=r_init until stop_fn(sig_float, r_ball) is True (checked at step
    ends).  Returns list of Steps and final (sig, r)."""
    old = ctx.prec
    ctx.prec = PREC_INT
    try:
        steps = []
        sig = 0.0               # exact dyadic float
        r = acb(r_init)
        h = h0
        while True:
            if stop_fn(sig, r):
                break
            if len(steps) >= maxsteps or sig > sig_max:
                raise RuntimeError('integration did not terminate')
            pi = prof.piece_index(sig)
            nb = prof.next_break(sig)
            while True:
                hh = h
                if nb is not None and sig + hh >= nb - 1e-12 * max(1.0, abs(nb)):
                    hh = nb - sig          # may round; then sig+hh set to nb exactly below
                    land = nb
                else:
                    land = sig + hh
                    hh = land - sig
                hh_up = hh * (1 + 1e-14) + 1e-300   # float upper bound of true land - sig
                # a-priori box
                rad = float(acb(r).rad()) if True else 0
                fr = f_c(r)
                rho = 2.0 * (float(abs(fr).upper()) * hh_up + rad) + 1e-60
                box = square(r.mid() if hasattr(r, 'mid') else r, rho)
                ok = False
                for _ in range(3):
                    M = float(abs(f_c(box)).upper())
                    if M == M and M != float('inf') and rad * (1 + 1e-12) + M * hh_up <= rho:
                        ok = True
                        break
                    rho *= 1.5
                    box = square(r.mid(), rho)
                if not ok:
                    h = hh / 2
                    continue
                # exact step: h_exact = land - sig  (both dyadic floats -> exact arb)
                hex_ = arb(land) - arb(sig)
                co = taylor_coeffs(prof, pi, arb(sig), r, N, sgn)
                Sint = arb(sig).union(arb(land))
                remc = taylor_coeffs(prof, pi, Sint, box, N + 1, sgn)[N]
                if not remc.is_finite():
                    h = hh / 2
                    continue
                err = float(abs(remc).upper()) * float(hex_.upper()) ** N
                if err > tol:
                    fac = (tol / err) ** (1.0 / N) * 0.8
                    h = hh * max(0.2, min(0.9, fac))
                    continue
                break
            st = Step()
            st.sig0 = sig
            st.h = hex_
            st.co = co + [remc]
            st.pi = pi
            st.box = box
            steps.append(st)
            r = st.eval(hex_)
            sig = land
            h = min(hmax, hh * 1.6)
        return steps, sig, r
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
