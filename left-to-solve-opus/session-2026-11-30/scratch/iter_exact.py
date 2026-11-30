"""Exact direct iteration following the Lean definition (truncated mod x^(N+1), y^(K+1)).
Represent bivariate series as dict-free 2D lists a[n][k] (Fraction), n<=N, k<=K."""
from fractions import Fraction as Fr
import sys, math, pickle

N = int(sys.argv[1]) if len(sys.argv) > 1 else 20
K = int(sys.argv[2]) if len(sys.argv) > 2 else 6

def zero():
    return [[Fr(0)] * (K + 1) for _ in range(N + 1)]

def mul(a, b):
    c = zero()
    for i in range(N + 1):
        ai = a[i]
        if not any(ai):
            continue
        for j in range(N + 1 - i):
            bj = b[j]
            if not any(bj):
                continue
            ci = c[i + j]
            for p in range(K + 1):
                if ai[p] == 0:
                    continue
                for q in range(K + 1 - p):
                    if bj[q]:
                        ci[p + q] += ai[p] * bj[q]
    return c

def add(a, b):
    return [[a[i][p] + b[i][p] for p in range(K + 1)] for i in range(N + 1)]

def X():
    c = zero(); c[1][0] = Fr(1); return c

def integ(a):
    c = zero()
    for i in range(N):
        for p in range(K + 1):
            c[i + 1][p] = a[i][p] / (i + 1)
    return c

def comp(g, s):
    # g(s) with g's inner (y) coefficients as constants: sum_n sum_p g[n][p] y^p s^n
    # Horner in n
    res = zero()
    for n in range(N, -1, -1):
        res = mul(res, s)
        for p in range(K + 1):
            res[0][p] += g[n][p]
    return res

def step(a):
    # x + integ(a).comp(y*a + (1-y)*x)
    s = zero()
    for i in range(N + 1):
        for p in range(K + 1):
            if p + 1 <= K:
                s[i][p + 1] += a[i][p]
    s[1][0] += 1
    if K >= 1:
        s[1][1] -= 1
    return add(X(), comp(integ(a), s))

iters = [X()]
for i in range(N):
    iters.append(step(iters[-1]))

# check stabilization: iter(n) and iter(N) agree on x^n coefficient
ok = True
for n in range(N + 1):
    for p in range(K + 1):
        if iters[n][n][p] != iters[N][n][p]:
            ok = False
print("stabilization iter(n)[x^n] == iter(N)[x^n]:", ok)
# check also iter(i) == iter(N) mod x^(i+1)
ok2 = all(iters[i][n][p] == iters[N][n][p] for i in range(N + 1) for n in range(i + 1) for p in range(K + 1))
print("iter(i) == iter(N) mod x^(i+1):", ok2)

T = [[math.factorial(n) * iters[n][n][p] for p in range(K + 1)] for n in range(N + 1)]
for n in range(min(N, 10) + 1):
    print(n, [str(t) for t in T[n]])
# support check: A - x has k <= n-2
supp = all(T[n][p] == 0 for n in range(N + 1) for p in range(K + 1) if p > n - 2 and not (n == 1 and p == 0))
print("support (T(n,k)=0 for k>n-2 except (1,0)):", supp)
print("T(1,0) =", T[1][0])
print("all integers:", all(t.denominator == 1 for row in T for t in row))
pickle.dump([[str(t) for t in row] for row in T], open(f"/tmp/claude-0/wf/scratch/T_exact_{N}_{K}.pkl", "wb"))
