import numpy as np, itertools, sys
for n in range(3,int(sys.argv[1])+1):
    perms=np.array(list(itertools.permutations(range(n))),dtype=np.int8)
    tot=np.zeros(len(perms),dtype=np.int64)
    for i,j,l in itertools.combinations(range(n),3):
        a=perms[:,i];b=perms[:,j];c=perms[:,l]
        ext=((a<b)&(c<b))|((b<a)&(b<c))
        tot+=ext.astype(np.int64)*(2**i)*(2**(n-1-l))
    mx=tot.max(); cnt=(tot==mx).sum()
    print(n,cnt,flush=True)
