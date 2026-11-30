import sympy as sp
from so_iter import iterate
from math import factorial
x, t = sp.symbols('x t')
K = 4
Nser = 14
hist = iterate(Nser, Nser)
Afin = hist[-1]
# A_k from iteration as polynomial in x (truncated)
def Aiter(k):
    return sum(sp.Rational(Afin.get((n, k), 0).numerator, Afin.get((n, k), 0).denominator) * x**n for n in range(Nser + 1))
Acol = {}
def Bcol(j):  # [y^j](A - x)
    return Acol[0] - x if j == 0 else Acol[j]
def coeff_prod(m, idx_total):
    # [y^idx_total] of A^{(m-1)} * (A-x)^m, using columns j < k
    # sum over compositions of idx_total into m+1 parts
    from itertools import product
    tot = 0
    def rec(parts_left, remaining):
        if parts_left == 0:
            if remaining == 0: yield ()
            return
        for j in range(remaining + 1):
            for rest in rec(parts_left - 1, remaining - j):
                yield (j,) + rest
    for comp in rec(m + 1, idx_total):
        term = sp.diff(Acol[comp[0]], x, m - 1)
        for j in comp[1:]:
            term = term * Bcol(j)
        tot += term
    return tot
Acol[0] = sp.exp(x) - 1
for k in range(1, K + 1):
    R = sum(coeff_prod(m, k - m) / sp.factorial(m) for m in range(1, k + 1))
    R = sp.expand(R)
    f = sp.diff(R, x)
    Ak = sp.exp(x) * sp.integrate(sp.expand(sp.exp(-t) * f.subs(x, t)), (t, 0, x))
    Ak = sp.expand(sp.simplify(Ak))
    Acol[k] = Ak
    # check ODE and initial condition
    assert sp.simplify(sp.diff(Ak, x) - Ak - f) == 0
    assert sp.simplify(Ak.subs(x, 0)) == 0
    ser = sp.series(Ak, x, 0, Nser + 1).removeO()
    diff = sp.expand(ser - Aiter(k))
    print('k =', k, 'ODE solution matches iteration up to x^%d:' % Nser, diff == 0)
    print('   A_%d =' % k, sp.collect(Ak, [sp.exp(a * x) for a in range(1, k + 2)]))
    egf = [sp.factorial(n) * ser.coeff(x, n) for n in range(Nser + 1)]
    print('   T(n,%d):' % k, egf)

print('--- transfer to o.g.f. ---')
for k in range(0, K + 1):
    Ak = sp.expand(Acol[k])
    F = 0
    for term in sp.Add.make_args(Ak):
        c, rest = term.as_independent(x)
        # rest = x^m * exp(a x)
        m = sp.degree(rest.subs(sp.exp(x), 1).subs(sp.exp(x), 1), x) if rest != 1 else 0
        a = 0
        for e in rest.atoms(sp.exp):
            a = sp.simplify(e.args[0] / x)
        mm = sp.Poly(sp.simplify(rest / sp.exp(a * x)), x)
        assert len(mm.terms()) == 1
        m = mm.terms()[0][0][0]
        cc = c * mm.terms()[0][1]
        F += cc * sp.factorial(m) * x**m / (1 - a * x)**(m + 1)
    D = sp.prod([(1 - (j + 1) * x)**(2 * (k - j) + 1) for j in range(k + 1)])
    Nk = sp.cancel(sp.together(F * D))
    Np = sp.Poly(Nk, x)
    P = sp.Poly(sp.cancel(Nk / x**(k + 1)), x)
    ser = sp.series(F, x, 0, 15).removeO()
    egfser = sp.series(Acol[k], x, 0, 15).removeO()
    ok = all(ser.coeff(x, n) == sp.factorial(n) * egfser.coeff(x, n) for n in range(15))
    low = min(mon[0] for mon in Np.monoms())
    print('k=%d: N polynomial deg %d (expect %d), x-valuation %d, deg P %d (expect %d), lcN/lcD=%s, ogf ok %s' % (
        k, Np.degree(), (k + 1)**2, low, P.degree(), k * (k + 1), Np.LC() / sp.Poly(D, x).LC(), ok))
