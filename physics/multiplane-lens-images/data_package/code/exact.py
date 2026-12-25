# Exact, complete image count for a multiplane point-mass lens with RATIONAL parameters (python-flint).
#
# Method A (algebraic, function count_exact):
#   P(z,w) = cleared-denominator lens polynomial over Q(i), Q(z,w) = conj(P)(w,z).  T(z) = Res_w(P,Q) in Q(i)[z],
#   M(z) = T(z) * conj(T)(z) in Q[z].  Every image x satisfies M(x) = 0.  All complex roots of M are isolated rigorously
#   (fmpz_poly.complex_roots).  For each root ball B:
#     - either |f| > 0 on B is proved by interval evaluation (pole-aware): no image at this root, or
#     - a Krawczyk test proves exactly one zero of f in a box that contains B and meets no other root ball: one image.
#   If every root is decided, the number of images is exactly the number of roots of the second kind.
# Method B (function count_subdiv): 2-D interval bisection of a square proved to contain all images, with interval
#   exclusion and Krawczyk existence/uniqueness tests.  No algebra; independent of method A.
#
# Lens format (JSON): {"m": [["1/2"], ["3/10","1/4"]], "p": [[["0","0"]], [["1/2","1/3"], ...]], "beta": "3/5", "y": ["1/100","0"]}
# three planes: "t": ["1/4","1/2","3/4"] instead of "beta".  All numbers are strings holding rationals or decimals.
import sys, json, time
pass
sys.path.insert(0, __import__('os').path.dirname(__import__('os').path.abspath(__file__)))
from fractions import Fraction as Fr
from flint import fmpq_mpoly_ctx, fmpq, fmpz, fmpz_poly, fmpq_poly, acb, arb, ctx
import lens as LN


class GQ:
    """Gaussian rational a + i b."""
    __slots__ = ("re", "im")

    def __init__(self, re, im=0):
        self.re = Fr(re); self.im = Fr(im)

    def conj(self):
        return GQ(self.re, -self.im)


def parse(d):
    """JSON with string rationals -> lens dict with Fractions / GQ."""
    L = {"m": [[Fr(v) for v in mm] for mm in d["m"]],
         "p": [[GQ(Fr(a), Fr(b)) for a, b in pp] for pp in d["p"]],
         "y": GQ(Fr(d["y"][0]), Fr(d["y"][1]))}
    if "beta" in d:
        L["beta"] = Fr(d["beta"])
    if "t" in d:
        L["t"] = [Fr(v) for v in d["t"]]
    return L


def to_float(L):
    c = lambda g: complex(float(g.re), float(g.im))
    F = {"m": [[float(v) for v in mm] for mm in L["m"]], "p": [[c(q) for q in pp] for pp in L["p"]], "y": c(L["y"])}
    if "beta" in L:
        F["beta"] = float(L["beta"])
    if "t" in L:
        F["t"] = [float(v) for v in L["t"]]
    return F


def betas_exact(L):
    K = len(L["m"])
    B = [[Fr(0)] * K for _ in range(K)]
    if K == 1:
        return B
    if K == 2:
        B[0][1] = L["beta"]
    else:
        t = L["t"]
        for j in range(K):
            for k in range(j + 1, K):
                B[j][k] = (t[k] - t[j]) / (t[k] * (1 - t[j]))
    return B


# ---------------------------------------------------------------------------------- polynomial elimination
def norm_poly(L):
    """M(z) in Z[z] (primitive), whose roots contain all images."""
    C = fmpq_mpoly_ctx.get(('z', 'w', 'I'), 'lex')
    z, w, I = C.gens()
    fq = lambda v: fmpq(v.numerator, v.denominator)

    def const(c):
        if isinstance(c, GQ):
            return C.constant(fq(c.re)) + C.constant(fq(c.im)) * I
        return C.constant(fq(Fr(c)))

    def constbar(c):
        if isinstance(c, GQ):
            return C.constant(fq(c.re)) - C.constant(fq(c.im)) * I
        return C.constant(fq(Fr(c)))

    cj = lambda c: c.conj() if isinstance(c, GQ) else c
    P = LN.build_P(L, ring=(z, w, const, cj))
    Q = LN.build_P(L, ring=(w, z, constbar, cj))
    R = P.resultant(Q, 1)
    # reduce modulo I^2 + 1
    deg = R.degrees()[0]
    T0 = [Fr(0)] * (deg + 1); T1 = [Fr(0)] * (deg + 1)
    for (ez, ew, eI), c in R.to_dict().items():
        assert ew == 0
        c = Fr(int(c.p), int(c.q))
        k = eI % 4
        if k == 0: T0[ez] += c
        elif k == 1: T1[ez] += c
        elif k == 2: T0[ez] -= c
        else: T1[ez] -= c
    t0 = fmpq_poly([fq(v) for v in T0]); t1 = fmpq_poly([fq(v) for v in T1])
    M = t0 * t0 + t1 * t1
    if M.degree() < 0:
        raise ValueError("resultant vanishes identically")
    num = M.numer() if hasattr(M, "numer") else fmpz_poly([int(c * M.denom()) for c in M.coeffs()])
    degT = max(t0.degree(), t1.degree())
    return num, degT, (P.degrees(), Q.degrees())


# ---------------------------------------------------------------------------------- interval evaluation of f
def _arb(v):
    return arb(fmpq(v.numerator, v.denominator))


def _acb(g):
    return acb(_arb(g.re), _arb(g.im))


class LensArb:
    def __init__(self, L):
        self.K = len(L["m"])
        self.m = [[_arb(v) for v in mm] for mm in L["m"]]
        self.p = [[_acb(q) for q in pp] for pp in L["p"]]
        self.y = _acb(L["y"])
        B = betas_exact(L)
        self.B = [[_arb(v) for v in row] for row in B]
        self.Lq = L

    def f_and_derivs(self, x):
        """f, f_x, f_xbar on the ball x (plain interval evaluation; may be non-finite near poles)."""
        K = self.K
        cj = lambda u: acb(u.real, -u.imag)
        a = []; ax = []; ab = []
        for k in range(K):
            xk = x; dx = acb(1); db = acb(0)
            for j in range(k):
                xk = xk - self.B[j][k] * a[j]; dx = dx - self.B[j][k] * ax[j]; db = db - self.B[j][k] * ab[j]
            R = acb(0); Rp = acb(0)
            for m, p in zip(self.m[k], self.p[k]):
                d = xk - p
                if d.contains(0):
                    return None
                R = R + m / d; Rp = Rp - m / (d * d)
            a.append(cj(R)); ax.append(cj(Rp) * cj(db)); ab.append(cj(Rp) * cj(dx))
        f = x - self.y; fx = acb(1); fb = acb(0)
        for k in range(K):
            f = f - a[k]; fx = fx - ax[k]; fb = fb - ab[k]
        return f, fx, fb

    def excluded(self, x):
        """True if |f| > 0 is proved on the ball x.  Handles one pole inside the ball by magnitude bounds."""
        K = self.K
        cj = lambda u: acb(u.real, -u.imag)
        a = [None] * K        # finite balls
        big = None            # (index j, lower bound of |a_j|)
        for k in range(K):
            if big is None:
                xk = x
                for j in range(k):
                    xk = xk - self.B[j][k] * a[j]
                zero_in = [d for d in [(xk - p) for p in self.p[k]] if d.contains(0)]
                if len(zero_in) == 0:
                    R = acb(0)
                    for m, p in zip(self.m[k], self.p[k]):
                        R = R + m / (xk - p)
                    a[k] = cj(R)
                elif len(zero_in) == 1:
                    # |R| >= m/|d|_upper - sum of the other terms
                    low = None; rest = arb(0)
                    for m, p in zip(self.m[k], self.p[k]):
                        d = xk - p
                        if d.contains(0):
                            up = d.abs_upper()
                            if not (up > 0):
                                # the ball is exactly an obstruction point (a pole of f): f is not defined there, no image
                                return bool(x.rad() == 0) if hasattr(x, "rad") else False
                            low = m / up
                        else:
                            rest = rest + (m / d).abs_upper()
                    low = low - rest
                    if not (low > 0):
                        return False
                    big = (k, low)
                else:
                    return False
            else:
                # a previous a_j is huge: |x_k| >= beta_jk * low - |x - other finite terms|
                j0, low = big
                xo = x
                for j in range(k):
                    if j != j0:
                        xo = xo - self.B[j][k] * a[j]
                lowx = self.B[j0][k] * low - xo.abs_upper()
                bound = arb(0)
                for m, p in zip(self.m[k], self.p[k]):
                    den = lowx - p.abs_upper()
                    if not (den > 0):
                        return False
                    bound = bound + m / den
                bu = bound.upper() if hasattr(bound, "upper") else bound
                a[k] = acb(arb(0, bu), arb(0, bu))
        f = x - self.y
        for k in range(K):
            if big is None or k != big[0]:
                f = f - a[k]
        if big is None:
            return bool(f.is_finite() and not f.contains(0))
        return bool(big[1] - f.abs_upper() > 0)

    def krawczyk(self, xc, rad):
        """Krawczyk test on the square box centre xc (complex float or acb mid), half-width rad (arb/float).
        Returns (ok, sign of Jacobian determinant, K-enclosure as (re arb, im arb))."""
        xm = acb(arb(xc.real), arb(xc.imag)) if isinstance(xc, complex) else acb(xc.real.mid(), xc.imag.mid())
        rad = arb(rad)
        ru = rad.upper()
        X = acb(arb(xm.real.mid(), ru), arb(xm.imag.mid(), ru))
        r0 = self.f_and_derivs(xm); r1 = self.f_and_derivs(X)
        if r0 is None or r1 is None:
            return False, 0, None
        f0 = r0[0]; _, fx, fb = r1
        if not (fx.is_finite() and fb.is_finite() and f0.is_finite()):
            return False, 0, None
        du = fx + fb; dv = acb(0, 1) * (fx - fb)
        J = [[du.real, dv.real], [du.imag, dv.imag]]
        j00, j01, j10, j11 = [float(J[i][j].mid()) for i in range(2) for j in range(2)]
        dj = j00 * j11 - j01 * j10
        if dj == 0:
            return False, 0, None
        Cm = [[arb(j11 / dj), arb(-j01 / dj)], [arb(-j10 / dj), arb(j00 / dj)]]
        fv = [f0.real, f0.imag]; xmv = [xm.real, xm.imag]
        ok = True; enc = []
        for i in range(2):
            Kc = xmv[i] - Cm[i][0] * fv[0] - Cm[i][1] * fv[1]
            for j in range(2):
                s = arb(1 if i == j else 0) - Cm[i][0] * J[0][j] - Cm[i][1] * J[1][j]
                Kc = Kc + s * arb(0, ru)
            enc.append(Kc)
            if not ((Kc.lower() > (xmv[i] - ru).upper()) and (Kc.upper() < (xmv[i] + ru).lower())):
                ok = False
        det = fx.real * fx.real + fx.imag * fx.imag - fb.real * fb.real - fb.imag * fb.imag
        sgn = 1 if det > 0 else (-1 if det < 0 else 0)
        return bool(ok), sgn, enc

    def det_and_mu(self, x):
        r = self.f_and_derivs(x)
        f, fx, fb = r
        det = fx.real * fx.real + fx.imag * fx.imag - fb.real * fb.real - fb.imag * fb.imag
        return det


def _upper(a):
    return a.upper()


def count_exact(L, prec=400, verbose=False):
    """Proved exact number of images.  Returns dict(n, images=[(complex, sign, rad)], undecided, degM, degT)."""
    old = ctx.prec
    ctx.prec = prec
    try:
        t0 = time.time()
        M, degT, degs = norm_poly(L)
        t1 = time.time()
        roots = M.complex_roots()
        t2 = time.time()
        A = LensArb(L)
        balls = [r for r, mult in roots]
        cen = [complex(float(b.real.mid()), float(b.imag.mid())) for b in balls]
        images = []; undec = []; nexcl = 0
        for i, b in enumerate(balls):
            if A.excluded(b):
                nexcl += 1
                continue
            # separation from the other root centres
            sep = min([abs(cen[i] - cen[k]) for k in range(len(cen)) if k != i] + [1.0])
            got = None
            for frac in (0.3, 0.1, 0.03, 1e-2, 1e-3, 1e-4, 1e-6, 1e-9, 1e-12, 1e-16, 1e-22, 1e-30):
                rad = frac * sep
                if rad <= 0:
                    continue
                ok, sgn, enc = A.krawczyk(b, rad)
                if ok and sgn != 0:
                    # the box must contain the root ball and no other root ball
                    X = acb(arb(b.real.mid(), arb(rad).upper()), arb(b.imag.mid(), arb(rad).upper()))
                    if not X.contains(b):
                        continue
                    if any(X.overlaps(balls[k]) for k in range(len(balls)) if k != i):
                        continue
                    got = (rad, sgn)
                    break
            if got is None:
                undec.append(cen[i])
            else:
                det = A.det_and_mu(b)
                images.append((cen[i], got[1], got[0], float(det.mid())))
        t3 = time.time()
        return dict(n=len(images), images=images, undecided=undec, nroots=len(balls), nexcluded=nexcl,
                    degM=int(M.degree()), degT=int(degT), degPQ=str(degs),
                    times=(round(t1 - t0, 2), round(t2 - t1, 2), round(t3 - t2, 2)))
    finally:
        ctx.prec = old


# ---------------------------------------------------------------------------------- method B: subdivision
def bounding_radius(A):
    """A radius R such that |f| > 0 is proved for all |x| >= R."""
    K = A.K
    R = 2.0
    for _ in range(60):
        Rl = arb(R)
        ok = True; abound = []
        for k in range(K):
            low = Rl
            for j in range(k):
                low = low - A.B[j][k] * abound[j]
            s = arb(0)
            for m, p in zip(A.m[k], A.p[k]):
                den = low - p.abs_upper()
                if not (den > 0):
                    ok = False; break
                s = s + m / den
            if not ok:
                break
            abound.append(s)
        if ok:
            tot = Rl - A.y.abs_upper()
            for s in abound:
                tot = tot - s
            if tot > 0:
                return R
        R *= 1.5
    raise ValueError


def count_subdiv(L, prec=64, minsize=1e-9, verbose=False, maxboxes=4000000):
    """Independent complete count by bisection.  Returns dict(n, images, unresolved, boxes)."""
    old = ctx.prec
    ctx.prec = prec
    try:
        A = LensArb(L)
        R = bounding_radius(A)
        stack = [(0.0, 0.0, R)]          # centre re, im, half-width (binary floats, exact)
        found = []                         # (cx, cy, rad, sign)
        unresolved = []
        nb = 0
        while stack:
            cx, cy, h = stack.pop()
            nb += 1
            if nb > maxboxes:
                unresolved.append((cx, cy, h)); break
            X = acb(arb(cx, h), arb(cy, h))
            if A.excluded(X):
                continue
            # skip boxes whose inflated version lies inside an already certified uniqueness box that has its zero elsewhere:
            done = False
            for (fx_, fy_, fr_, s_, enc) in found:
                if abs(cx - fx_) + h <= fr_ and abs(cy - fy_) + h <= fr_:
                    # box inside certified box: the only zero there is inside enc; if X misses enc, X has no zero
                    if not (X.real.overlaps(enc[0]) and X.imag.overlaps(enc[1])):
                        done = True
                    else:
                        done = True      # zero already counted
                    break
            if done:
                continue
            ok, sgn, enc = A.krawczyk(complex(cx, cy), 1.5 * h)
            if ok and sgn != 0:
                found.append((cx, cy, 1.5 * h, sgn, enc))
                continue
            if enc is not None and sgn != 0:
                # every zero of f in the inflated box lies in the Krawczyk enclosure; if that misses X, X has no zero
                if (not X.real.overlaps(enc[0])) or (not X.imag.overlaps(enc[1])):
                    continue
            if h < minsize:
                unresolved.append((cx, cy, h)); continue
            h2 = h / 2
            for sx in (-1, 1):
                for sy in (-1, 1):
                    stack.append((cx + sx * h2, cy + sy * h2, h2))
        # merge duplicates: two certified boxes hold the same zero iff the enclosure of one lies inside the other box
        imgs = []
        refined = []
        for (cx, cy, r, s, enc) in found:
            # shrink the enclosure by repeated Krawczyk steps around its midpoint (the zero stays inside each enclosure)
            for _ in range(40):
                er = max(float(enc[0].rad()), float(enc[1].rad()))
                if er < 1e-13:
                    break
                ok, s2, enc2 = A.krawczyk(complex(float(enc[0].mid()), float(enc[1].mid())), 1.05 * er)
                if not ok:
                    break
                e2r = max(float(enc2[0].rad()), float(enc2[1].rad()))
                if e2r >= er:
                    break
                enc = enc2
            refined.append((cx, cy, r, s, enc))
        for (cx, cy, r, s, enc) in refined:
            dup = False
            for (ox, oy, orr, os_, oenc) in imgs:
                inside = (enc[0].lower() > ox - orr) and (enc[0].upper() < ox + orr) and (enc[1].lower() > oy - orr) and (enc[1].upper() < oy + orr)
                disjoint = (not enc[0].overlaps(oenc[0])) or (not enc[1].overlaps(oenc[1]))
                if inside:
                    dup = True; break
                if not disjoint:
                    # cannot decide: refine by a smaller Krawczyk box around the enclosure midpoint
                    dup = None; break
            if dup is None:
                unresolved.append((cx, cy, r))
            elif not dup:
                imgs.append((cx, cy, r, s, enc))
        return dict(n=len(imgs), images=[(complex(float(e[0].mid()), float(e[1].mid())), s) for (_, _, _, s, e) in imgs],
                    unresolved=unresolved, boxes=nb, R=R)
    finally:
        ctx.prec = old


if __name__ == "__main__":
    d = json.load(open(sys.argv[1]))
    L = parse(d)
    r = count_exact(L)
    print("algebraic: images", r["n"], "undecided", len(r["undecided"]), "roots of M", r["nroots"], "deg T", r["degT"],
          "parities +%d -%d" % (sum(1 for i in r["images"] if i[1] > 0), sum(1 for i in r["images"] if i[1] < 0)), "times", r["times"])
    r2 = count_subdiv(L)
    print("subdivision: images", r2["n"], "unresolved", len(r2["unresolved"]), "boxes", r2["boxes"], "R", r2["R"])
