from fractions import Fraction as Fr
from math import factorial
import sys

KMAX = int(sys.argv[1]) if len(sys.argv) > 1 else 5
NMAX = int(sys.argv[2]) if len(sys.argv) > 2 else 18

# ---------- exponential polynomials: dict (a,m) -> Fraction, term c x^m e^{ax}
def clean(f):
    return {k: v for k, v in f.items() if v != 0}

def add(f, g, s=1):
    h = dict(f)
    for k, v in g.items():
        h[k] = h.get(k, 0) + s * v
    return clean(h)

def scal(c, f):
    return clean({k: c * v for k, v in f.items()})

def mul(f, g):
    h = {}
    for (a, m), u in f.items():
        for (b, n), v in g.items():
            key = (a + b, m + n)
            h[key] = h.get(key, 0) + u * v
    return clean(h)

def deriv(f):
    h = {}
    for (a, m), c in f.items():
        if m > 0:
            h[(a, m - 1)] = h.get((a, m - 1), 0) + c * m
        if a != 0:
            h[(a, m)] = h.get((a, m), 0) + c * a
    return clean(h)

def evalat0(f):
    return sum((c for (a, m), c in f.items() if m == 0), Fr(0))

def solve_ode(f):
    """y' - y = f, y(0)=0, f exp-poly. returns y."""
    y = {}
    for (a, m), c in f.items():
        if a == 1:
            key = (1, m + 1)
            y[key] = y.get(key, 0) + c / (m + 1)
        else:
            d = Fr(a - 1)
            # q' + d q = x^m : q = sum_i (-1)^i m!/(m-i)! x^{m-i} / d^{i+1}
            for i in range(m + 1):
                coef = Fr((-1) ** i * factorial(m), factorial(m - i)) / d ** (i + 1)
                key = (a, m - i)
                y[key] = y.get(key, 0) + c * coef
    y = clean(y)
    C = -evalat0(y)
    y = add(y, {(1, 0): C})
    return y

def taylor(f, n):
    """coefficient of x^n in f"""
    s = Fr(0)
    for (a, m), c in f.items():
        if n >= m:
            s += c * Fr(a) ** (n - m) / factorial(n - m) if not (a == 0 and n > m) else 0
    return s

# ---------- bivariate (list over y-degree of exp-polys), truncated at y-degree K
def bmul(F, G, K):
    H = [dict() for _ in range(K + 1)]
    for i, f in enumerate(F):
        if i > K: break
        for j, g in enumerate(G):
            if i + j > K: break
            H[i + j] = add(H[i + j], mul(f, g))
    return H

def compute_A(KMAX):
    A = []
    Rs = []
    for k in range(KMAX + 1):
        # R_k = sum_{m=1..k} [y^{k-m}] A^{(m-1)} (A-x)^m / m!
        R = {}
        for m in range(1, k + 1):
            K = k - m
            Ad = []
            for j in range(K + 1):
                g = A[j]
                for _ in range(m - 1):
                    g = deriv(g)
                Ad.append(g)
            Amx = [add(A[0], {(0, 1): Fr(1)}, -1)] + [A[j] for j in range(1, K + 1)]
            P = [ {(0,0):Fr(1)} ] + [dict() for _ in range(K)]
            for _ in range(m):
                P = bmul(P, Amx, K)
            term = bmul(Ad, P, K)[K]
            R = add(R, scal(Fr(1, factorial(m)), term))
        Rs.append(R)
        rhs = deriv(R)
        if k == 0:
            rhs = add(rhs, {(0, 0): Fr(1)})
        Ak = solve_ode(rhs)
        A.append(Ak)
    return A, Rs

# ---------- Lean iteration, truncated mod x^{N+1}, y-degree <= K
def lean_T(N, K):
    # poly: dict (n,k)->Fr, n = x-degree, k = y-degree
    def pmul(p, q):
        r = {}
        for (n1, k1), u in p.items():
            for (n2, k2), v in q.items():
                if n1 + n2 <= N and k1 + k2 <= K:
                    r[(n1 + n2, k1 + k2)] = r.get((n1 + n2, k1 + k2), 0) + u * v
        return {kk: vv for kk, vv in r.items() if vv != 0}
    def padd(p, q):
        r = dict(p)
        for kk, vv in q.items():
            r[kk] = r.get(kk, 0) + vv
        return {kk: vv for kk, vv in r.items() if vv != 0}
    X = {(1, 0): Fr(1)}
    it = dict(X)
    T = {}
    for step in range(N + 1):
        # record coefficient of x^step from iter step
        for k in range(K + 1):
            T[(step, k)] = factorial(step) * it.get((step, k), Fr(0))
        if step == N:
            break
        # integ
        G = {(n + 1, k): c / (n + 1) for (n, k), c in it.items() if n + 1 <= N}
        # S = y*it + (1-y)*x
        S = {}
        for (n, k), c in it.items():
            if k + 1 <= K:
                S[(n, k + 1)] = S.get((n, k + 1), 0) + c
        S = padd(S, {(1, 0): Fr(1)})
        if K >= 1:
            S = padd(S, {(1, 1): Fr(-1)})
        # G(S)
        maxdeg = max(n for (n, k) in G) if G else 0
        res = {}
        Spow = {(0, 0): Fr(1)}
        for d in range(0, maxdeg + 1):
            coeffs = {k: c for (n, k), c in G.items() if n == d}
            if coeffs:
                cy = {(0, k): c for k, c in coeffs.items()}
                res = padd(res, pmul(cy, Spow))
            Spow = pmul(Spow, S)
        it = padd(X, res)
    return T

if __name__ == '__main__':
    A, Rs = compute_A(KMAX)
    T = lean_T(NMAX, KMAX)
    ok_all = True
    for k in range(KMAX + 1):
        Ak = A[k]
        # compare Taylor coefficients
        mism = [n for n in range(NMAX + 1) if factorial(n) * taylor(Ak, n) != T[(n, k)]]
        # structure
        pure = {key: c for key, c in Ak.items() if key[0] == 0}
        maxa = max(a for (a, m) in Ak)
        maxw = max(m + 2 * a for (a, m) in Ak)
        degs = {}
        for (a, m) in Ak:
            degs[a] = max(degs.get(a, -1), m)
        degbound_ok = all(degs[a] <= 2 * (k + 1 - a) for a in degs if a >= 1)
        tight = {a: (degs.get(a, None), 2 * (k + 1 - a)) for a in range(1, k + 2)}
        # e^x part of R_k weight
        R = Rs[k]
        e1w = max([m + 2 for (a, m) in R if a == 1], default=None)
        Rw = max([m + 2 * a for (a, m) in R], default=None)
        print(f"k={k}: taylor mismatches vs Lean iter (n<= {NMAX}): {mism}")
        print(f"   pure poly part = {pure}  max a = {maxa}  max weight = {maxw} (bound {2*k+2})")
        print(f"   deg p_(k,a) vs bound: {tight}  all ok: {degbound_ok}")
        print(f"   R_k max weight = {Rw} (bound {2*k+2}), e^x part of R_k max weight = {e1w} (bound {2*k+1})")
        ok = (not mism) and pure == {(0, 0): Fr(-1)} and maxa <= k + 1 and maxw <= 2 * k + 2 and degbound_ok
        ok_all &= ok
    print("ALL OK" if ok_all else "FAIL")
