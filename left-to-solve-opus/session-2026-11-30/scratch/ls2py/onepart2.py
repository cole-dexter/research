import sys, math, pickle, time
sys.path.insert(0,'.')
from ctiler import ctile2
seeds,cov=pickle.load(open('coverable.pkl','rb'))
area=lambda S: sum(k*(k+1) for k in S)
LIM=float(sys.argv[1])
for N in range(22,int(sys.argv[2])+1):
    U=set(range(1,N+1)); hits=[]
    for m,lst in cov.items():
        X={k for k in range(1,22) if m>>k&1}
        if not lst: continue
        B=sorted(U-X); A=area(B); s=math.isqrt(A)
        if s*s==A and s>=max(B)+2: hits.append((B,s,lst))
    res={'T':0,'F':0,'U':0}
    for B,s,lst in hits:
        r=ctile2(B,s,LIM)
        if r: res['T']+=1; print("FOUND",N,B,s,r,[seeds[i] for i in lst]); sys.stdout.flush(); sys.exit(0)
        elif r is False: res['F']+=1
        else: res['U']+=1
    print("N",N,"candidates",len(hits),res); sys.stdout.flush()
