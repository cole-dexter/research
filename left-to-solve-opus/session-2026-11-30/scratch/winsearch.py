import pickle, sys, time
from sympy import isprime, primerange
from base import cpe
Bmax=float(sys.argv[1]); single_pmax=int(float(sys.argv[2]))
res=pickle.load(open('Q_1e12.pkl','rb'))
S=[s for s in primerange(7,2*10**7) if s%6==1]
def is_power(v,q):
    f=0
    while v%q==0: v//=q; f+=1
    return f if v==1 else -1
t0=time.time(); pairs=0; cands=0; sols=[]
for Q,c,fac in res:
    if Q>Bmax or Q%2==0: continue
    if any(e%3==1 for p,e in fac): continue
    if len(fac)==1 and fac[0][0]>single_pmax: continue
    p1=fac[0][0]; P=fac[-1][0]
    for s in S:
        if s>=2*p1: break
        X=s+2; D=X*c-s*Q
        if D<=0: break
        pairs+=1
        if D==2: sols.append(("Qprime_itself",fac,s)); continue
        A=X*c
        lo=(A//D)-2; hi=(A//D)+2
        for q in range(max(lo,P+1),hi+1):
            if q%3!=2: continue
            # exact window test
            if not (q*D > A-2*D and q*D < A+D): continue
            if not isprime(q): continue
            cands+=1
            g=q*q+q+1
            den=A*q*q-g*s*Q
            for eps,cls in ((q*q+1,2),(q+1,0)):
                num=2*g-A*eps
                if den==0:
                    if num==0: sols.append(("degenerate",fac,q,s))
                    continue
                if num%den: continue
                v=num//den
                if v<=1: continue
                f=is_power(v,q)
                if f>=2 and f%3==cls:
                    if A*cpe(q,f)==s*Q*q**f+2:
                        sols.append((fac,(q,f),s))
print("pairs",pairs,"cands",cands,"time",round(time.time()-t0,1))
print("solutions",sols)
