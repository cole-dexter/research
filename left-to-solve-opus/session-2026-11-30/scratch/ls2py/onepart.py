import sys, math, pickle, time
sys.path.insert(0,'.')
from ctiler import ctile2
seeds,cov=pickle.load(open('coverable.pkl','rb'))
area=lambda S: sum(k*(k+1) for k in S)
LIM=float(sys.argv[1])
for N in range(22,int(sys.argv[2])+1):
    U=set(range(1,N+1)); T=area(U); hits=[]
    for m,lst in cov.items():
        X={k for k in range(1,22) if m>>k&1}
        if not lst: continue  # need >=2 parts: X nonempty
        B=sorted(U-X); A=area(B); s=math.isqrt(A)
        if s*s==A and s>=max(B)+2: hits.append((B,s,lst))
    print("N",N,"one-big-part candidates",len(hits)); sys.stdout.flush()
    for B,s,lst in hits:
        t=time.time(); r=ctile2(B,s,LIM)
        print("  B",B,"side",s,"->",r if not r else "TILED","%.1fs"%(time.time()-t),"X parts",[(seeds[i][1],seeds[i][2]) for i in lst]); sys.stdout.flush()
        if r: print("FOUND",N,B,s,r,[ (seeds[i]) for i in lst]); sys.exit(0)
