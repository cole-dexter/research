"""Closed-form columns A_k as exponential polynomials via the column ODE of step (1),
check claim C_k, the projection argument, and the transfer/degree count of step (3)."""
import sympy as sp, math, pickle, sys
from fractions import Fraction as Fr

x = sp.symbols('x')
KMAX = int(sys.argv[1]) if len(sys.argv) > 1 else 6

# exp-poly: dict a -> sympy Poly in x over QQ
def ep_clean(d):
    return {a: p for a, p in d.items() if not p.is_zero}
def ep_add(u, v):
    r = dict(u)
    for a, p in v.items():
        r[a] = r.get(a, sp.Poly(0, x, domain='QQ')) + p
    return ep_clean(r)
def ep_scale(u, c):
    return ep_clean({a: p * c for a, p in u.items()})
def ep_mul(u, v):
    r = {}
    for a, p in u.items():
        for b, q in v.items():
            r[a + b] = r.get(a + b, sp.Poly(0, x, domain='QQ')) + p * q
    return ep_clean(r)
def ep_diff(u):
    return ep_clean({a: p * a + p.diff(x) for a, p in u.items()})
def ep_const(c):
    return ep_clean({0: sp.Poly(c, x, domain='QQ')})
def ep_poly(expr):
    return ep_clean({0: sp.Poly(expr, x, domain='QQ')})

def solve_ode(f):
    """A' - A = f, A(0)=0; A = e^x int_0^x e^{-t} f dt"""
    res = {}
    for a, q in f.items():
        if a == 1:
            Q = q.integrate()  # zero constant term
            res = ep_add(res, {1: Q})
        else:
            c = sp.Rational(a - 1)
            r = sp.Poly(0, x, domain='QQ')
            der = q
            i = 0
            while not der.is_zero:
                r = r + der * ((-1) ** i / c ** (i + 1))
                der = der.diff(x)
                i += 1
            r0 = r.eval(0)
            res = ep_add(res, {a: r})
            res = ep_add(res, {1: sp.Poly(-r0, x, domain='QQ')})
    return res

A = []  # A[k] exp-poly
Amx = []  # (A - x)_k
for k in range(KMAX + 1):
    # R_k = sum_{m=1..k} [y^{k-m}] A^{(m-1)} (A-x)^m / m!
    Rk = {}
    for m in range(1, k + 1):
        # y-series of A^{(m-1)} truncated at index k-m
        L = k - m
        Ad = []
        for j in range(L + 1):
            u = A[j]
            for _ in range(m - 1):
                u = ep_diff(u)
            Ad.append(u)
        # (A-x)^m truncated
        pw = [ep_const(1)] + [{} for _ in range(L)]
        for _ in range(m):
            new = [{} for _ in range(L + 1)]
            for i in range(L + 1):
                for j in range(L + 1 - i):
                    new[i + j] = ep_add(new[i + j], ep_mul(pw[i], Amx[j]))
            pw = new
        term = {}
        for i in range(L + 1):
            term = ep_add(term, ep_mul(Ad[i], pw[L - i]))
        Rk = ep_add(Rk, ep_scale(term, sp.Rational(1, math.factorial(m))))
    f = ep_add(ep_const(1 if k == 0 else 0), ep_diff(Rk))
    Ak = solve_ode(f)
    A.append(Ak)
    Amx.append(ep_add(Ak, ep_poly(-x)) if k == 0 else Ak)
    # Check C_k
    exps = sorted(Ak.keys())
    degs = {a: Ak[a].degree() for a in exps}
    pi0 = Ak.get(0)
    ck_poly = (pi0 is not None and pi0.as_expr() == -1)
    ck_deg = all(a <= k + 1 and degs[a] <= 2 * (k + 1 - a) for a in exps if a >= 1)
    ck_exp = all(a >= 0 for a in exps)
    # e^x part of R_k weight
    Rw = {a: (Rk[a].degree() + 2 * a) for a in Rk}
    print(f"k={k}: exponents={exps}, degs={degs}, bound 2(k+1-a)={ {a: 2*(k+1-a) for a in exps if a>=1} }")
    print(f"   C_k poly part == -1: {ck_poly}; deg bounds ok: {ck_deg}; max weight R_k by a: {Rw}")
    print(f"   pi(R_k) = {Rk.get(0).as_expr() if 0 in Rk else 0}")

pickle.dump({k: {a: [str(c) for c in A[k][a].all_coeffs()] for a in A[k]} for k in range(KMAX + 1)},
            open('/tmp/claude-0/wf/scratch/closed_form.pkl', 'wb'))

# Transfer to ogf and degree count
results = {}
for k in range(KMAX + 1):
    Ak = A[k]
    F = 0
    for a, p in Ak.items():
        for (mm,), c in p.terms():
            c = sp.Rational(c)
            if a == 0:
                F += c * math.factorial(mm) * x ** mm
            else:
                F += c * math.factorial(mm) * x ** mm / (1 - a * x) ** (mm + 1)
    D = sp.prod([(1 - (j + 1) * x) ** (2 * (k - j) + 1) for j in range(k + 1)])
    Nk = sp.Poly(sp.cancel(sp.together(F * D)), x, domain='QQ')
    Dp = sp.Poly(sp.expand(D), x, domain='QQ')
    low = min(mm for (mm,), c in Nk.terms())
    Pk = sp.Poly(sp.cancel(Nk.as_expr() / x ** (k + 1)), x, domain='QQ')
    print(f"k={k}: deg N={Nk.degree()} (deg D={Dp.degree()}), LC(N)={Nk.LC()}, -LC(D)={-Dp.LC()},"
          f" lowest x-power of N={low}, deg P={Pk.degree()} (k(k+1)={k*(k+1)}), P(0)={Pk.eval(0)}")
    # series coefficients n![x^n]A_k from exp-poly, compare against F's Taylor coeffs
    ser = sp.series(F, x, 0, 30).removeO()
    results[k] = [sp.Rational(ser.coeff(x, n)) for n in range(30)]
    # also check rational terms * D have degree <= deg D - 1
    worst = -1
    for a, p in Ak.items():
        if a == 0:
            continue
        for (mm,), c in p.terms():
            t = sp.Poly(sp.cancel(x ** mm / (1 - a * x) ** (mm + 1) * D), x)
            worst = max(worst, t.degree())
    print(f"   max degree of (rational term)*D = {worst} (deg D - 1 = {Dp.degree()-1})")
    if k <= 3:
        print("   P_k =", Pk.as_expr())

pickle.dump({k: [str(v) for v in results[k]] for k in results}, open('/tmp/claude-0/wf/scratch/closed_series.pkl', 'wb'))
