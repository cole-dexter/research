import sys, math, itertools, time
sys.path.insert(0,'.')
from ctiler import ctile2
M=int(sys.argv[1])
seeds=[]; unk=[]
t0=time.time()
for mask in range(1,1<<M):
    S=[i+1 for i in range(M) if mask>>i&1]
    A=sum(k*(k+1) for k in S); s=math.isqrt(A)
    if s*s!=A or s<max(S)+2 or len(S)<2: continue
    r=ctile2(S,s,2e6)
    if r: seeds.append((S,s))
    elif r is None: unk.append((S,s))
print("time",time.time()-t0)
print("seeds",len(seeds),"unknown",len(unk))
for S,s in seeds: print(s,S)
print("UNK"); 
for S,s in unk[:30]: print(s,S)
