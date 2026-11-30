import numpy as np
N=4_000_000
sv=np.ones(N+1,dtype=bool); sv[:2]=False
for i in range(2,int(N**0.5)+1):
    if sv[i]: sv[i*i::i]=False
pc=np.cumsum(sv)
# a=3, b not mult of 3, b>=4
res=[]
for r in (1,2):
    mask = sv.copy(); mask[np.arange(N+1)%3!=r]=False
    cm=np.cumsum(mask)
    b=np.arange(4,N//2)
    b=b[b%3==r]
    s=2*b-3
    cnt = 1 + (cm[s]-cm[b-1])   # primes in [b,s] congruent b mod 3, plus prime 3
    ratio = cnt/pc[s]
    i=np.argmin(ratio); res.append((r,int(b[i]),float(ratio[i])))
    # also min over b>1000
    sel=b>1000; j=np.argmin(ratio[sel]); res.append(('b>1000',r,int(b[sel][j]),float(ratio[sel][j])))
print(res, 13/66)
