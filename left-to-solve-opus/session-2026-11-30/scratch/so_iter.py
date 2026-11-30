#!/usr/bin/env python3
# support-ode lens: compute A via the Lean iteration (truncated and, for small n, exact)
from fractions import Fraction as Fr
import sys

def mul(a, b, N):
    r = {}
    for (n1, k1), c1 in a.items():
        for (n2, k2), c2 in b.items():
            n = n1 + n2
            if n > N: continue
            key = (n, k1 + k2)
            r[key] = r.get(key, 0) + c1 * c2
    return {k: v for k, v in r.items() if v != 0}

def add(a, b):
    r = dict(a)
    for k, v in b.items():
        r[k] = r.get(k, 0) + v
    return {k: v for k, v in r.items() if v != 0}

def scal(c, a):
    return {k: c * v for k, v in a.items() if c * v != 0}

def integ(a):
    return {(n + 1, k): v / (n + 1) for (n, k), v in a.items()}

def compose(G, S, N):
    # G(S) where G is a series in x with coefficients in Q[y]; S substituted for x
    # G = sum_n g_n(y) x^n -> sum_n g_n(y) S^n
    maxn = max((n for (n, k) in G), default=0)
    res = {}
    powS = {(0, 0): Fr(1)}
    byn = {}
    for (n, k), v in G.items():
        byn.setdefault(n, {})[(0, k)] = v
    for n in range(0, maxn + 1):
        if n > 0:
            powS = mul(powS, S, N)
        if n in byn:
            res = add(res, mul(byn[n], powS, N))
    return res

X = {(1, 0): Fr(1)}
Y = {(0, 1): Fr(1)}

def step(A, N):
    G = integ(A)
    # S = y*A + (1-y)*x
    S = add(mul(Y, A, N), add(X, scal(Fr(-1), mul(Y, X, N))))
    return add(X, compose(G, S, N))

def iterate(steps, N):
    A = dict(X)
    hist = [A]
    for i in range(steps):
        A = step(A, N)
        hist.append(A)
    return hist

if __name__ == '__main__':
    N = int(sys.argv[1]) if len(sys.argv) > 1 else 10
    hist = iterate(N, N)
    A = hist[-1]
    from math import factorial
    # support check
    bad = [(n, k) for (n, k) in A if (n, k) != (1, 0) and k > n - 2]
    print('support violations (excluding x):', bad)
    for n in range(N + 1):
        row = [factorial(n) * A.get((n, k), 0) for k in range(n)]
        print(n, [str(r) for r in row])
