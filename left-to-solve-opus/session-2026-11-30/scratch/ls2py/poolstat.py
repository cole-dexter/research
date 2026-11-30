import sys, time, random
sys.path.insert(0,'.')
exec(open('pool.py').read().split("N=int(sys.argv[1])")[0])
M=int(sys.argv[1]); s=int(sys.argv[2]); LIM=float(sys.argv[3]); TT=float(sys.argv[4])
pool=list(range(1,M+1)); rng=random.Random(5)
t0=time.time(); tries=0; sets=set()
while time.time()-t0<TT:
    tries+=1
    r=tilepool(pool,s,LIM,rng.getrandbits(63)|1)
    if r: sets.add(frozenset(r))
print("M",M,"s",s,"tries",tries,"distinct sets",len(sets))
for S in list(sets)[:5]: print(sorted(S))
