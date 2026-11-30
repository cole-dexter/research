# Exhaustive search for two-prime solutions Q = p^a q^b (p<q primes = 5 mod 6), any N = 3 mod 6 with N<=2p-1, p<N
# using the pinning lemma q in {floor(U), floor(U)-1}, U = N c(p^a)/F(p^a), and exact exponent determination.
import sys, time
from multiprocessing import Pool
from lib import cpp, is_prime
ALIST=[2,3,5,6,8,9,11,12,14,15,17,18]
def work(p):
    out=[]; cnt=0; fakes=[]
    pre=[(a,p**a,cpp(p,a)) for a in ALIST]
    for m in range(1,p,6):
        N=2*p-m
        if N<9: continue
        s=N-2
        for a,A,cA in pre:
            X=N*cA; Fa=X-s*A
            if Fa<=0: out.append(('Fa<=0',p,m,a)); continue
            U=X//Fa
            for q in (U,U-1):
                if q<=p or q%6!=5: continue
                cnt+=1
                q2=q*q; Dq=q2+q+1
                Gam=s*A*Dq-X*q2
                if Gam<=0: continue
                for E,cls in ((q2+1,2),(q+1,0)):
                    num=X*E-2*Dq
                    if num%Gam: continue
                    v=num//Gam
                    b=0
                    while v%q==0: v//=q; b+=1
                    if v!=1 or b<2 or b%3!=cls: continue
                    # candidate: exact check
                    ok = N*cA*cpp(q,b)==s*A*q**b+2
                    rec=(p,a,q,b,N,ok,is_prime(q))
                    if ok and is_prime(q): out.append(('SOLUTION',)+rec)
                    else: fakes.append(rec)
    return p,cnt,out,fakes
if __name__=='__main__':
    lo=int(sys.argv[1]); hi=int(sys.argv[2])
    ps=[x for x in range(max(lo,5),hi) if x%6==5 and is_prime(x)]
    t=time.time(); tot=0; sols=[]; fk=[]
    with Pool(4) as pool:
        for p,cnt,out,fakes in pool.imap_unordered(work,ps,chunksize=4):
            tot+=cnt; sols+=out; fk+=fakes
    print("range",lo,hi,"primes",len(ps),"q-candidates",tot,"time",round(time.time()-t,1))
    print("solutions/flags:",sols)
    print("fake (non-prime q or failing exact):",fk[:20],len(fk))
