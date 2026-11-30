from so_iter import *
from fractions import Fraction as Fr
N = 11
A = iterate(N, N)[-1]
G = integ(A)
G = {k: v for k, v in G.items() if k[0] <= N}
def dx(a):
    return {(n - 1, k): n * v for (n, k), v in a.items() if n > 0}
B = add(A, scal(Fr(-1), X))  # A - x
rhs = add(X, G)
Bm = {(0, 0): Fr(1)}
Ader = dict(A)  # A^{(m-1)}
fact = 1
ym = {(0, 0): Fr(1)}
for m in range(1, N + 1):
    Bm = mul(Bm, B, N)
    ym = mul(ym, Y, N)
    fact *= m
    term = scal(Fr(1, fact), mul(ym, mul(Ader, Bm, N), N))
    rhs = add(rhs, term)
    Ader = dx(Ader)
diff = add(A, scal(Fr(-1), rhs))
print('A - (x + G + sum y^m A^(m-1)(A-x)^m/m!) nonzero terms up to x^%d:' % N, {k: v for k, v in diff.items() if k[0] <= N})
# also: G(S) directly vs Taylor sum
S = add(mul(Y, A, N), add(X, scal(Fr(-1), mul(Y, X, N))))
GS = compose(G, S, N)
print('fixed point residual A - x - G(S):', {k: v for k, v in add(A, scal(Fr(-1), add(X, GS))).items() if k[0] <= N})
