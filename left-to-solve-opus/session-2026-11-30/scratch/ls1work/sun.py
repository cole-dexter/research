N = 1203
# p[n][k] partitions of n into exactly k parts
p = [[0]*(N+1) for _ in range(N+1)]
p[0][0] = 1
for n in range(1, N+1):
    for k in range(1, n+1):
        p[n][k] = p[n-1][k-1] + (p[n-k][k] if n-k >= k else 0)
def poly(n):
    return [p[n][k] for k in range(1, n+1)]  # coeff of x^(k-1)
def mul(a,b):
    r = [0]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        if x:
            for j,y in enumerate(b):
                r[i+j] += x*y
    return r
bad = []
for n in range(1, (N-1)//2+1):
    A = poly(2*n); B = poly(2*n-1); C = poly(2*n+1)
    s = mul(A,A); t = mul(B,C)
    L = max(len(s), len(t))
    s += [0]*(L-len(s)); t += [0]*(L-len(t))
    neg = [i for i in range(L) if s[i]-t[i] < 0]
    if neg: bad.append((n, neg[:5])); print("counterexample n=", n, neg[:5], flush=True)
print("checked up to n =", (N-1)//2, "bad:", bad[:5])
