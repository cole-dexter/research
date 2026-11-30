import math
def rowLen(n): return (math.isqrt(8*n+1)-1)//2
def parts(n):
    L=rowLen(n); s=0; prev=0; runs=0
    for j in range(1,L+1):
        if j%2==1: v = 1 if n%j==0 else 0
        else: v = 1 if (n-j//2)%j==0 else 0
        s += v if j%2==1 else -v
        if s!=0 and (j==1 or prev==0): runs+=1
        prev=s
    c = 1 if (L>0 and s!=0) else 0
    return max(2*runs-c,0)
def middivs(n):
    r=[]
    m=math.isqrt(n//2)
    while 2*m*m<n: m+=1
    while m*m<=n:
        if n%m==0: r.append((m,n//m))
        m+=1
    return r
for (k,ln) in [(5591723860,14),(11890646440,13),(2477402378,12)]:
    ps=[parts(k-1+i) for i in range(ln+2)]
    ok = all(p%2==1 for p in ps[1:-1]) and ps[0]%2==0 and ps[-1]%2==0
    print(k,ln,"parts:",ps,"IsStart:",ok)
    for i in range(ln):
        print("  ",k+i,middivs(k+i)[:2])
