"""
k-reflective planar billiards: jets of the k-fold reflection (return) map, denominator-free form.

Shape of the periodic k-gon (vertices 1..k cyclic, edge j joins vertex j to j+1, length l_j):
    p_j = cot(phi_j),  phi_j = angle between the mirror tangent at vertex j and the edges (turning angle 2 phi_j)
    q_j = l_{j-1} / l_j                     (prod q_j = 1)
Mirror j in a local coordinate z (scaled arclength-like):  omega_j(z) = z + i h_j(z),
    h_j(z) = sum_{n>=2} b_{j,n} z^n          (b_{j,2} = positive multiple of curvature * sign conventions)
Reflection law at mirror j, between mirrors j-1 and j+1 (derivation in KILLTEST.md, section 2):
    Im{ (1 - i h_j'(z_j))^2 * [1 + (p_j+i) w_j - (p_{j-1}-i) q_{j-1} w_{j-1}]
                            * [1 + (p_{j+1}+i) w_{j+1} - (p_j-i) q_j w_j] } = 0 ,   w_j = omega_j(z_j)
It is solved for z_{j+1} as a power series (pivot = 1).  k-reflectivity <=> (z_{k+1}, z_{k+2}) == (z_1, z_2) = (u,v).
The degree-n part of this identity involves b_{j,2..n+1} and is linear in b_{j,n+1}.
The series never uses closure of the polygon; closure is 3 extra polynomial equations (closure_eqs) + prod q = 1.

Shape variables may be numeric (fmpq) or ring variables.
"""
from flint import fmpq_mpoly_ctx, fmpq
import time


class Jets:
    def __init__(self, k, N, p=None, q=None, symbolic=False, extra_names=()):
        self.k, self.N = k, N
        names = ['u', 'v']
        self.symbolic = symbolic
        self.shapenames = ['p%d' % j for j in range(1, k + 1)] + ['q%d' % j for j in range(1, k + 1)]
        if symbolic:
            names += self.shapenames
        self.jetnames = ['b%d%d' % (j, n) for n in range(2, N + 2) for j in range(1, k + 1)]
        names += self.jetnames + list(extra_names)
        self.names = names
        self.ctx = fmpq_mpoly_ctx.get(tuple(names), 'degrevlex')
        g = dict(zip(names, self.ctx.gens()))
        self.g = g
        self.one = self.ctx.from_dict({tuple([0] * len(names)): fmpq(1)})
        self.zero = self.one - self.one
        self.u, self.v = g['u'], g['v']
        if symbolic:
            self.p = [g['p%d' % j] for j in range(1, k + 1)]
            self.q = [g['q%d' % j] for j in range(1, k + 1)]
        else:
            self.p = [self.one * fmpq(x) for x in p]
            self.q = [self.one * fmpq(x) for x in q]
        self.b = [[g['b%d%d' % (j, n)] for n in range(2, N + 2)] for j in range(1, k + 1)]

    # ---- truncated graded arithmetic: a series is a list [c_0..c_N], c_d homogeneous of degree d in (u,v)
    def S(self, poly=None, deg=0):
        s = [self.zero] * (self.N + 1)
        if poly is not None:
            s[deg] = poly
        return s

    def sadd(self, a, b): return [x + y for x, y in zip(a, b)]
    def ssub(self, a, b): return [x - y for x, y in zip(a, b)]
    def sneg(self, a): return [-x for x in a]

    def pm(self, a, b):
        N = self.N; out = [self.zero] * (N + 1)
        nza = [i for i in range(N + 1) if not a[i].is_zero()]
        nzb = [i for i in range(N + 1) if not b[i].is_zero()]
        for i in nza:
            for j in nzb:
                if i + j <= N:
                    out[i + j] = out[i + j] + a[i] * b[j]
        return out

    def cmul(s, a, b):
        return (s.ssub(s.pm(a[0], b[0]), s.pm(a[1], b[1])), s.sadd(s.pm(a[0], b[1]), s.pm(a[1], b[0])))

    def h(self, j, x):
        """h_j(x), h_j'(x) for a series x with zero constant term."""
        pw = x; f = self.S(); fp = self.S()
        for n in range(2, self.N + 2):
            bn = self.S(self.b[j][n - 2])
            fp = self.sadd(fp, self.pm(self.S(self.b[j][n - 2] * n), pw))      # pw = x^(n-1)
            pw = self.pm(pw, x)
            f = self.sadd(f, self.pm(bn, pw))
        return f, fp

    def step(self, j, zprev, z):
        """reflection at mirror j (0-based): returns z_{j+1}."""
        k = self.k; one = self.S(self.one); S = self.S
        jp, jn = (j - 1) % k, (j + 1) % k
        hp_, _ = self.h(jp, zprev)
        hj, dhj = self.h(j, z)
        wprev = (zprev, hp_); w = (z, hj)
        pj, pp, pn = S(self.p[j]), S(self.p[jp]), S(self.p[jn])
        qj, qp = S(self.q[j]), S(self.q[jp])
        c = self.cmul((one, self.sneg(dhj)), (one, self.sneg(dhj)))
        t1 = self.cmul((pj, one), w)
        t2 = self.cmul((self.pm(pp, qp), self.sneg(qp)), wprev)
        W = self.cmul(c, (self.ssub(self.sadd(one, t1[0]), t2[0]), self.ssub(t1[1], t2[1])))
        t3 = self.cmul((self.pm(pj, qj), self.sneg(qj)), w)
        A = self.cmul(W, (self.ssub(one, t3[0]), self.sneg(t3[1])))[1]
        Wn = self.cmul(W, (pn, one))
        B, C = Wn[1], Wn[0]
        assert B[0] == self.one and A[0].is_zero()
        r = self.ssub(B, one)
        Binv = one; t = one
        for n in range(self.N):
            t = self.pm(t, self.sneg(r))
            Binv = self.sadd(Binv, t)
        AB = self.pm(A, Binv); CB = self.pm(C, Binv)
        y = self.sneg(AB)
        for it in range(self.N):
            fy, _ = self.h(jn, y)
            y = self.sneg(self.sadd(AB, self.pm(fy, CB)))
        return y

    def return_map(self, verbose=False):
        k = self.k
        zs = [self.S(self.u, 1), self.S(self.v, 1)]
        t0 = time.time()
        for j in range(1, k + 1):
            zs.append(self.step(j % k, zs[-2], zs[-1]))
            if verbose:
                print('  step', j, 'terms', sum(len(c) for c in zs[-1]), 'time %.1fs' % (time.time() - t0), flush=True)
        self.zs = [sum(z, self.zero) for z in zs]
        return self.zs[k] - self.u, self.zs[k + 1] - self.v

    def coeffs_by_degree(self, p):
        out = {}; buckets = {}
        for e, c in p.to_dict().items():
            buckets.setdefault((e[0], e[1]), {})[(0, 0) + tuple(e[2:])] = c
        for key in sorted(buckets):
            out.setdefault(key[0] + key[1], []).append(self.ctx.from_dict(buckets[key]))
        return out

    def equations(self, verbose=False):
        r1, r2 = self.return_map(verbose)
        eq = {}
        for r in (r1, r2):
            for deg, lst in self.coeffs_by_degree(r).items():
                eq.setdefault(deg, []).extend(lst)
        return eq

    def closure_eqs(self):
        """polynomial closure conditions in (p,q): angle closure, 2 edge closure, prod q = 1."""
        k = self.k; one = self.one; zero = self.zero
        P = (one, zero)
        for j in range(k):
            P = (P[0] * self.p[j] - P[1], P[0] + P[1] * self.p[j])      # prod (p_j + i)
        angle = P[1]
        # sum_j l_j prod_{i<=j}(p_i+i) prod_{i>j}(p_i-i),  l_j = q_{j+1}...q_k
        S = (zero, zero)
        for j in range(k):
            term = (one, zero)
            for i in range(k):
                f = (self.p[i], one) if i <= j else (self.p[i], -one)
                term = (term[0] * f[0] - term[1] * f[1], term[0] * f[1] + term[1] * f[0])
            l = one
            for i in range(j + 1, k):
                l = l * self.q[i]
            S = (S[0] + l * term[0], S[1] + l * term[1])
        pq = one
        for x in self.q:
            pq = pq * x
        return [angle, S[0], S[1], pq - one]





def rational_polygon(k, m, lam_free):
    """edges E_j = lam_j (1+i m_j)^2; returns (p, q) rational.  tan(phi_j) = (m_j-m_{j-1})/(1+m_j m_{j-1})."""
    m = [fmpq(x) for x in m]; lam = [fmpq(x) for x in lam_free]
    E = [((1 - x * x), 2 * x) for x in m]
    sx = sum(l * e[0] for l, e in zip(lam, E)); sy = sum(l * e[1] for l, e in zip(lam, E))
    (a, c), (b, d) = E[k - 2], E[k - 1]
    det = a * d - b * c
    lam = lam + [(-sx * d + b * sy) / det, (-a * sy + c * sx) / det]
    assert all(l > 0 for l in lam), lam
    ell = [l * (1 + x * x) for l, x in zip(lam, m)]
    # vertex j (0-based) sits between edge j-1 and edge j
    p = [(1 + m[j] * m[j - 1]) / (m[j] - m[j - 1]) for j in range(k)]
    q = [ell[j - 1] / ell[j] for j in range(k)]
    return p, q
