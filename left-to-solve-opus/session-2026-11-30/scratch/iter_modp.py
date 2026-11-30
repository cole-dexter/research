"""Direct iteration (Lean def) mod a prime p < 2^28, truncated mod x^(N+1), y^(K+1).
Then compute N_k = F_k * D_k mod x^(N+1) and check degree/leading coeff/divisibility."""
import numpy as np, sys, math, pickle
from sympy import prevprime

N = int(sys.argv[1]) if len(sys.argv) > 1 else 60
K = int(sys.argv[2]) if len(sys.argv) > 2 else 6
P = int(sys.argv[3]) if len(sys.argv) > 3 else prevprime(2**28)

def mul(a, b):
    c = np.zeros((N + 1, K + 1), dtype=np.int64)
    for p in range(K + 1):
        ap = a[:, p]
        if not ap.any():
            continue
        for q in range(K + 1 - p):
            bq = b[:, q]
            if not bq.any():
                continue
            conv = np.convolve(ap, bq)[: N + 1] % P
            c[:, p + q] = (c[:, p + q] + conv) % P
    return c

inv = [0] + [pow(i, P - 2, P) for i in range(1, N + 2)]

def integ(a):
    c = np.zeros_like(a)
    for i in range(N):
        c[i + 1] = (a[i] * inv[i + 1]) % P
    return c

def comp(g, s):
    res = np.zeros((N + 1, K + 1), dtype=np.int64)
    for n in range(N, -1, -1):
        res = mul(res, s)
        res[0] = (res[0] + g[n]) % P
    return res

def step(a):
    s = np.zeros_like(a)
    s[:, 1:] = a[:, :-1]
    s[1, 0] = (s[1, 0] + 1) % P
    if K >= 1:
        s[1, 1] = (s[1, 1] - 1) % P
    r = comp(integ(a), s)
    r[1, 0] = (r[1, 0] + 1) % P
    return r

a = np.zeros((N + 1, K + 1), dtype=np.int64); a[1, 0] = 1
for i in range(N):
    a = step(a)

T = np.zeros_like(a)
for n in range(N + 1):
    T[n] = (a[n] * (math.factorial(n) % P)) % P

def polmul(u, v):
    return [int(x) % P for x in np.convolve(np.array(u, dtype=object), np.array(v, dtype=object))]

for k in range(K):
    D = [1]
    for j in range(k + 1):
        e = 2 * (k - j) + 1
        for _ in range(e):
            D = polmul(D, [1, (-(j + 1)) % P])
    degD = len(D) - 1
    assert degD == (k + 1) ** 2
    lcD = D[-1]
    F = [int(T[n, k]) for n in range(N + 1)]
    Nk = polmul(F, D)[: N + 1]
    nz = [i for i, c in enumerate(Nk) if c % P]
    top = max(nz); low = min(nz)
    print(f"k={k}: degD={degD}, nonzero N coeffs in [{low},{top}] (checked up to x^{N}),"
          f" N_top == -lc(D) mod p: {Nk[top] == (-lcD) % P}, top==degD: {top == degD},"
          f" x^(k+1)|N: {low >= k + 1}, lowest = {low}")
pickle.dump(T.tolist(), open(f"/tmp/claude-0/wf/scratch/T_modp_{N}_{K}_{P}.pkl", "wb"))
print("p =", P)
