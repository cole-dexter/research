"""Exact checks of the elementary upper bound N <= 2(g^2+g+1) for one mass in front of g masses (Theorem 1).
P1 = (zw-1-yw) A - zw B,  P2 = (zw-1-ybar z) Abar - zw Bbar,
A = prod(zw-beta-pbar_l z), B = sum m_l prod_{k!=l}(zw-beta-pbar_k z), Abar, Bbar the same with p_l w.
(a) symbolic (g = 1,2,3; beta, m, p, pbar, y, ybar free symbols): bidegrees, restrictions to z = infinity, lowest-order forms at (inf,0).
(b) random rational lenses: degree of the resultant, multiplicity of z = 0, number of remaining roots.
(c) the certified 14-image lens: exact resultant, 14 simple remaining roots, and every certified image is a root."""
import sys, json, random
pass
import sympy as sp
z, w, s, b, y, yb, lam = sp.symbols('z w s beta y ybar lam')
def polys(g, b, m, p, pb, y, yb):
    A = sp.prod([z*w - b - pb[l]*z for l in range(g)]); Ab = sp.prod([z*w - b - p[l]*w for l in range(g)])
    B = sum(m[l]*sp.prod([z*w - b - pb[k]*z for k in range(g) if k != l]) for l in range(g))
    Bb = sum(m[l]*sp.prod([z*w - b - p[k]*w for k in range(g) if k != l]) for l in range(g))
    return sp.expand((z*w - 1 - y*w)*A - z*w*B), sp.expand((z*w - 1 - yb*z)*Ab - z*w*Bb)
def low(F):   # lowest-order form at s = w = 0
    G = sp.Poly(F, s, w); d = min(i + j for i, j in G.monoms())
    return d, sp.factor(sum(c*s**i*w**j for (i, j), c in G.terms() if i + j == d))
for g in (1, 2, 3):
    m = sp.symbols('m1:%d' % (g+1)); p = sp.symbols('p1:%d' % (g+1)); pb = sp.symbols('q1:%d' % (g+1))
    P1, P2 = polys(g, b, m, p, pb, y, yb)
    # the polynomials are the numerators of the lens equation and its conjugate
    z2 = z - b/w; w2 = w - b/z
    E1 = z - 1/w - y - sum(m[l]/(w2 - pb[l]) for l in range(g)); A = sp.prod([z*w - b - pb[l]*z for l in range(g)])
    if g < 3: assert sp.simplify(sp.together(E1*w*A - P1)) == 0
    dg = [(sp.Poly(P, z, w).degree(z), sp.Poly(P, z, w).degree(w)) for P in (P1, P2)]
    F1 = sp.expand(s**(g+1)*P1.subs(z, 1/s)); F2 = sp.expand(s**(g+1)*P2.subs(z, 1/s))
    print('g', g, 'bidegrees', dg, '| on z=inf:', sp.factor(F1.subs(s, 0)), ',', sp.factor(F2.subs(s, 0)))
    print('   at (inf,0): order, lowest form:', low(F1), low(F2), '| bound', 2*(g+1)**2 - 2*g)
random.seed(4); Q = lambda: sp.Rational(random.randint(-40, 40), random.randint(7, 23))
def count(g, b, m, p, y):
    c = sp.conjugate
    P1, P2 = polys(g, b, m, p, [c(x) for x in p], y, c(y))
    T = sp.Poly(sp.resultant(P1, P2, w), z, extension=sp.I); k = 0
    while T.eval(0) == 0: T = T.quo(sp.Poly(z, z, extension=sp.I)); k += 1
    sq = sp.gcd(T, T.diff()).degree()
    return T.degree() + k, k, T.degree(), sq, T
for g in (1, 2):
    for _ in range(3):
        r = count(g, sp.Rational(random.randint(1, 19), 20), [abs(Q()) + sp.Rational(1, 9) for _ in range(g)], [Q() + sp.I*Q() for _ in range(g)], Q() + sp.I*Q())
        print('random g', g, 'deg T', r[0], 'mult of 0', r[1], 'remaining', r[2], 'repeated', r[3], flush=True)
d = json.load(open('../lenses/lens12_14images.json')); R = sp.Rational
r = count(2, R(d['beta']), [R(x) for x in d['m'][1]], [R(a) + sp.I*R(c) for a, c in d['p'][1]], R(d['y'][0]) + sp.I*R(d['y'][1]))
print('14-image lens: deg T', r[0], 'mult of 0', r[1], 'remaining', r[2], 'repeated', r[3])
im = [complex(float(l.split()[1]), float(l.split()[2])) for l in open('../logs/lens12_14images_verify50.txt') if l.split() and l.split()[0].isdigit()]
import numpy as np
rt = [complex(t) for t in r[4].nroots(n=30)]
print('   largest distance from a certified image to the nearest root of T:', max(min(abs(a - t) for t in rt) for a in im), 'from a root to the nearest image:', max(min(abs(a - t) for a in im) for t in rt))
