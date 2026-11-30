N=3*10**6
spf=list(range(N+1))
i=2
while i*i<=N:
    if spf[i]==i:
        for j in range(i*i,N+1,i):
            if spf[j]==j: spf[j]=i
    i+=1
def c_pp(p,e):
    s=0;i=0
    while 3*i<e: s+=p**(e-3*i)-p**(e-3*i-1); i+=1
    return 1+(s//3 if p%3==1 else s)
def v2(x):
    if x==0: return 99
    v=0
    while x%2==0: x//=2; v+=1
    return v
viol=[]; cnt=0
for B in range(3,N+1,2):
    n=B; c=1; ok=True; sqfree=True
    while n>1:
        p=spf[n]; e=0
        while n%p==0: n//=p; e+=1
        if p%3!=2: ok=False; break
        if e>=2: sqfree=False
        c*=c_pp(p,e)
    if not ok or sqfree: continue
    cnt+=1
    if v2(B-c)>v2(c-1): viol.append((B,c,v2(B-c),v2(c-1)))
print('odd non-squarefree B checked',cnt,'violations of v2(B-c)<=v2(c-1):',len(viol),viol[:10])
