import sys
N = int(sys.argv[1])
M = 2*N+2
# p[n][k] partitions of n into exactly k parts: p(n,k)=p(n-1,k-1)+p(n-k,k)
p = [[0]*(M+1) for _ in range(M+1)]
p[0][0]=1
for n in range(1,M+1):
    for k in range(1,n+1):
        p[n][k] = p[n-1][k-1] + (p[n-k][k] if n-k>=0 else 0)
def poly(n):
    return [p[n][k] for k in range(1,n+1)]  # coeff of x^(k-1)
def mul(a,b):
    r=[0]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        if x:
            for j,y in enumerate(b): r[i+j]+=x*y
    return r
bad=[]
for n in range(1,N+1):
    A=mul(poly(2*n),poly(2*n))
    B=mul(poly(2*n-1),poly(2*n+1))
    L=max(len(A),len(B))
    A+= [0]*(L-len(A)); B+=[0]*(L-len(B))
    neg=[i for i in range(L) if A[i]-B[i]<0]
    if neg: bad.append((n,neg[:5])); print("FAIL",n,neg[:5],flush=True)
print("done",N,len(bad))
# also odd version for curiosity
