from so_iter import *
from math import factorial
N = 11
hist = iterate(N, N)
final = hist[-1]
# stability: coefficient of x^n in iter m equals final for all m >= n-1?
first_ok = {}
for n in range(N + 1):
    for m in range(N + 1):
        ok = all(hist[m].get((n, k), 0) == final.get((n, k), 0) for k in range(n + 1))
        if ok and all(all(hist[mm].get((n, k), 0) == final.get((n, k), 0) for k in range(n + 1)) for mm in range(m, N + 1)):
            first_ok[n] = m
            break
print('first step from which x^n coefficient is final:', first_ok)
# support of each iterate
for m in range(N + 1):
    bad = [(n, k) for (n, k) in hist[m] if (n, k) != (1, 0) and k > n - 2]
    if bad: print('iterate', m, 'violations', bad[:5])
print('iterates support ok')
# exact (untruncated) iterates up to 3
H = iterate(3, 10**6)
for m in range(4):
    deg = max(n for (n, k) in H[m])
    print('exact iter', m, 'x-degree', deg, 'terms', len(H[m]))
    for n in range(min(deg, N) + 1):
        for k in range(n + 2):
            if H[m].get((n, k), 0) != hist[m].get((n, k), 0):
                print('MISMATCH', m, n, k)
    bad = [(n, k) for (n, k) in H[m] if (n, k) != (1, 0) and k > n - 2]
    print(' exact support violations', bad[:5])
