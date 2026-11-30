import math
N=2*10**6
spf=list(range(N+1))
i=2
while i*i<=N:
    if spf[i]==i:
        for j in range(i*i,N+1,i):
            if spf[j]==j: spf[j]=i
    i+=1
def phi_pp(p,m): return p**m-p**(m-1)
def c_pp(p,e):
    s=0;i=0
    while 3*i<e: s+=phi_pp(p,e-3*i); i+=1
    return 1+(s//3 if p%3==1 else s)
hits={}
for B in range(2,N+1):
    n=B; c=1; ok=True
    while n>1:
        p=spf[n]; e=0
        while n%p==0: n//=p; e+=1
        if p%3!=2: ok=False; break
        c*=c_pp(p,e)
    if not ok: continue
    T=B-c
    if T==0: continue
    num=2*(c-1)
    if num%T==0:
        v=num//T; hits.setdefault(v,[]).append(B)
for v in sorted(hits): print(v, hits[v][:8], len(hits[v]))
