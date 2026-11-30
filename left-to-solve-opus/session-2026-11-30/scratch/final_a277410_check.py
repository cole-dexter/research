# Independent check of the Lean statement of oeis-a277410, literal iteration mod p.
# T(n,k) = n! * [x^n y^k] iter_n, iterates truncated mod x^(M+1), y^(K+1) (valid: S has zero x-constant term).
import sys
p = (1 << 61) - 1
M = int(sys.argv[1]) if len(sys.argv) > 1 else 40
K = int(sys.argv[2]) if len(sys.argv) > 2 else 5
inv = [0] + [pow(i, p - 2, p) for i in range(1, M + 3)]

def zero():
    return [[0] * (K + 1) for _ in range(M + 1)]

def mul(a, b):
    r = zero()
    for i in range(M + 1):
        ai = a[i]
        if not any(ai):
            continue
        for j in range(M + 1 - i):
            bj = b[j]
            if not any(bj):
                continue
            ri = r[i + j]
            for s in range(K + 1):
                if ai[s]:
                    for t in range(K + 1 - s):
                        if bj[t]:
                            ri[s + t] = (ri[s + t] + ai[s] * bj[t]) % p
    return r

def add(a, b):
    return [[(a[i][s] + b[i][s]) % p for s in range(K + 1)] for i in range(M + 1)]

def X():
    r = zero(); r[1][0] = 1; return r

def integ(a):
    r = zero()
    for i in range(M):
        for s in range(K + 1):
            r[i + 1][s] = a[i][s] * inv[i + 1] % p
    return r

def comp(a, S):
    # Horner
    r = zero()
    for i in range(M, -1, -1):
        r = mul(r, S)
        for s in range(K + 1):
            r[0][s] = (r[0][s] + a[i][s]) % p
    return r

def Svar(B):
    # y*B + (1-y)*x
    r = zero()
    for i in range(M + 1):
        for s in range(K):
            r[i][s + 1] = B[i][s]
    r[1][0] = (r[1][0] + 1) % p
    r[1][1] = (r[1][1] - 1) % p
    return r

fact = [1]
for i in range(1, M + 1):
    fact.append(fact[-1] * i % p)

it = X()
T = [[0] * (K + 1) for _ in range(M + 1)]
iters = [it]
for n in range(1, M + 1):
    it = add(X(), comp(integ(it), Svar(it)))
    iters.append(it)
for n in range(M + 1):
    for k in range(K + 1):
        T[n][k] = fact[n] * iters[n][n][k] % p
# stabilization check: iters[N] coeff n == iters[n] coeff n for N>=n
stab = all(iters[N][n][k] == iters[n][n][k] for n in range(M + 1) for N in range(n, M + 1) for k in range(K + 1))
print("stabilization (iter N coeff n == iter n coeff n for N>=n):", stab)
# also check iter n coeff n vs iter n-1 coeff n (paper says final at step n-1)

def polmul(a, b):
    r = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            r[i + j] = (r[i + j] + x * y) % p
    return r

def tosigned(v):
    return v if v < p // 2 else v - p

for k in range(K + 1):
    D = [1]
    for j in range(k + 1):
        for _ in range(2 * (k - j) + 1):
            D = polmul(D, [1, (-(j + 1)) % p])
    F = [T[n][k] for n in range(M + 1)]
    N = polmul(F, D)[:M + 1]
    nz = [i for i, c in enumerate(N) if c]
    degD = len(D) - 1
    assert degD == (k + 1) ** 2
    lcD = D[-1]
    top_ok = (N[degD] == (-lcD) % p) if degD <= M else None
    vanish_above = all(N[i] == 0 for i in range(degD + 1, M + 1))
    low = min(nz) if nz else None
    print(f"k={k}: degD={degD}, nonzero range of N=[{low},{max(nz)}], vanish above degD: {vanish_above}, "
          f"N[degD]==-lc(D): {top_ok}, x^(k+1)|N: {low >= k+1}, natDeg P = {max(nz) - (k + 1)} vs k(k+1)={k*(k+1)}")
    if k <= 2:
        print("   P coeffs:", [tosigned(N[i]) for i in range(k + 1, max(nz) + 1)])
print("rows:", [[tosigned(T[n][k]) for k in range(min(n, K) + 1)] for n in range(1, 7)])
