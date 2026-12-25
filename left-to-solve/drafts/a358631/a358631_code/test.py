from defs import *
import sys
N = int(sys.argv[1]); M = int(sys.argv[2])
bad1=bad2=bad4=0
for n in range(0, 2**N):
    w = wt(n)
    row = [T(n,k) for k in range(1, w+3)]
    if row[0] != factorial(w+1)*A347205(n):
        bad1+=1
        if bad1<5: print('c1 fail', n, row[0], factorial(w+1)*A347205(n))
    if sum((-1)**k * row[k-1] for k in range(1,w+3)) != 0:
        bad2+=1
        if bad2<5: print('c2 fail', n, row)
    for m in range(0, M):
        lhs = sum(m**(i-1)*row[i-1] for i in range(1, w+3))
        rhs = factorial(w+1)*A347205(2**m*(2*n+1))
        if lhs != rhs:
            bad4+=1
            if bad4<5: print('c4 fail', n, m, lhs, rhs)
print('bad', bad1, bad2, bad4)
a = A052852_list(N+3)
s = 0
for n in range(0, N+1):
    # sum over k < 2^n
    pass
cum = 0
idx = 0
for n in range(0, N+1):
    while idx < 2**n:
        w = wt(idx)
        cum += sum(T(idx,j) for j in range(1,w+3))
        idx += 1
    print(n, cum, 2*a[n+1], cum == 2*a[n+1])
