import math, sys
def rowLen(n): return (math.isqrt(8*n+1)-1)//2
def A237048(n,j):
    if j%2==1: return 1 if n%j==0 else 0
    m = n - j//2
    if m < 0: m = 0  # Nat subtraction
    return 1 if m % j == 0 else 0
def Tlist(n):
    L=rowLen(n); t=[0]*(L+1); s=0
    for j in range(1,L+1):
        s += (1 if (j+1)%2==0 else -1)*A237048(n,j); t[j]=s
    return t,L
def parts(n):
    t,L=Tlist(n)
    runs=sum(1 for k in range(1,L+1) if t[k]!=0 and (k==1 or t[k-1]==0))
    c = 1 if t[L]!=0 else 0  # T n 0 = 0 when L=0
    return max(2*runs - c, 0)
b={}
for line in open(sys.argv[1]):
    p=line.split()
    if len(p)==2 and not line.startswith('#'): b[int(p[0])]=int(p[1])
bad=[n for n in b if parts(n)!=b[n]]
print("b-file entries",len(b),"mismatches",bad[:10])
def hasmid(n):
    m=math.isqrt(n//2)
    while m*m*2<n: m+=1
    # m >= sqrt(n/2)
    mm=m
    while mm*mm<=n:
        if n%mm==0: return True
        mm+=1
    return False
bad2=[n for n in range(1,200001) if (parts(n)%2==1)!=hasmid(n)]
print("parity vs middle-divisor mismatches up to 2e5:",bad2[:10])
# compute a(n) from Lean defs for small range
N=200000
odd=[parts(n)%2==1 for n in range(N+2)]
first={}
n=1
while n<=N:
    if odd[n]:
        s=n
        while n<=N and odd[n]: n+=1
        ln=n-s
        if ln not in first: first[ln]=s
    else: n+=1
print(sorted(first.items()))
