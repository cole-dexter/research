from sympy import primerange
P=list(primerange(3,2000))
surv=[]
for n in range(3,20000,6):
    ok=False
    for p in P:
        r=pow(2,n,p)
        if (r-n)%p==0 and 2**n-n!=p: ok=True;break
        if (r+n)%p==0 and 2**n+n!=p: ok=True;break
    if not ok: surv.append(n)
print(len(surv), surv[:40])
