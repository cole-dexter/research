import pickle,sys
from sympy import factorint, isprime
from base import cpe
B=float(sys.argv[1]); mode=sys.argv[2]  # mode 's1' or 'sbig'
res=pickle.load(open('Q_1e12.pkl','rb'))
res=[(Q,c,f) for Q,c,f in res if Q<=B]
# add Q'=1? single prime case known; skip
found=[]
cnt=0
for Q,c,fac in res:
    # prune: odd primes must have e not 1 mod 3
    if any(p>2 and e%3==1 for p,e in fac): continue
    pmax=fac[-1][0]
    if mode=='s1':
        Ss=[1]
    else:
        if Q%2==0: continue
        p1=fac[0][0]
        Ss=[s for s in range(7,2*p1,6) if isprime(s)]
    for s in Ss:
        X=s+2
        N=X*c-2
        E=N-s*Q
        for p in factorint(N):
            if p<=pmax or p%3!=2: continue
            if E%(p-1)!=0: continue
            cnt+=1
            e=2
            while p**e <= 10**6*s*Q*p:  # generous
                if p==2 or e%3!=1:
                    qq=p**e
                    if X*c*cpe(p,e)==s*Q*qq+2:
                        print("SOLUTION",fac,(p,e),s); found.append((fac,p,e,s))
                e+=1
print("candidates passing first tests:",cnt,"solutions:",found)
