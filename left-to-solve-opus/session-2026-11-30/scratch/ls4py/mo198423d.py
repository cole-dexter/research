import random, sys
from fractions import Fraction
exec(open('/tmp/claude-0/wf/scratch/ls4py/mo198423.py').read().split('worst=None')[0])
random.seed(int(sys.argv[1]) if len(sys.argv)>1 else 1)
def random_B(k,N,nperm):
    # sum of N permutation matrices drawn from a few random perms
    perms=[random.sample(range(k),k) for _ in range(nperm)]
    B=[[0]*k for _ in range(k)]
    for t in range(N):
        p=random.choice(perms)
        for i in range(k): B[i][p[i]]+=1
    return B
best=None
import time
t0=time.time()
while time.time()-t0<float(sys.argv[2]):
    k=random.choice([3,3,4,4,5])
    N=random.randint(3, {3:14,4:8,5:5}[k])
    M=random.randint(1,N-1)
    B=random_B(k,N,random.randint(3,6))
    l,r=lhs_rhs(k,M,N,B)
    ratio=l/r
    if best is None or ratio<best[0]:
        best=(ratio,k,M,N,B); print(float(ratio),k,M,N,B); sys.stdout.flush()
    if l<r: print("COUNTER",k,M,N,B,float(l),float(r)); sys.stdout.flush()
