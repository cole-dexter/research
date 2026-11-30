import sys
M=int(sys.argv[1])
def mul(a,b):
    c=[0]*(M+1)
    for i,x in enumerate(a):
        if x:
            for j in range(M+1-i):
                if b[j]: c[i+j]+=x*b[j]
    return c
def inv1m(k):  # 1/(1-q^k)
    a=[0]*(M+1)
    for j in range(0,M+1,k): a[j]=1
    return a
def onem(k):
    a=[0]*(M+1); a[0]=1
    if k<=M: a[k]-=1
    return a
E=[0]*(M+1); E[0]=1
for i in range(1,M//2+1): E=mul(E,onem(2*i))
worst={}
for k in range(1,12):
    S=[0]*(M+1)
    # gauss(n-1,k-1)=prod_{i<k-1}(1-q^{n-1-i}) / prod_{i=1}^{k-1}(1-q^i)
    for n in range(k, M+1):
        e=k*(k-1)//2+(k+1)*n
        if e>M: break
        t=[0]*(M+1); t[e]=1
        for i in range(1,n+1): t=mul(t,inv1m(i))
        for i in range(k-1): t=mul(t,onem(n-1-i))
        for i in range(1,k): t=mul(t,inv1m(i))
        S=[x+y for x,y in zip(S,t)]
    C=mul(E,S)
    neg=[(j,C[j]) for j in range(M+1) if C[j]<0]
    print(k, "neg:", neg[:5], "first nonzero coeffs:", [C[j] for j in range(M+1) if C[j]!=0][:8], flush=True)
