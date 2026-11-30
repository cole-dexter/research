import math, sys
from fractions import Fraction
def test(r, K):
    # a = pi, b = pi*r : energy = i^2 + j^2/r^2
    # generate energies
    # need lambda_K Dirichlet; bound: count ~ (pi/4) * t * r ... choose T
    T = 4*K/(math.pi*r)*1.5 + 50
    D=[]; 
    imax=int(math.sqrt(T))+2
    for i in range(1,imax):
        for j in range(1,int(r*math.sqrt(max(T-i*i,0)))+2):
            e=i*i+(j/r)**2
            if e<=T: D.append(e)
    D.sort()
    bad=[]
    for k in range(1,K+1):
        t=D[k-1]
        eps=1e-9*max(1,t)
        # Neumann count <= t
        cnt=0
        for i in range(0,int(math.sqrt(t))+2):
            rem=t-i*i
            if rem< -eps: break
            jm = int(math.floor(r*math.sqrt(max(rem,0))+1e-9))
            cnt+=jm+1
        need = k+int(math.floor(4*math.sqrt(k/math.pi)))+1
        if cnt<need: bad.append((k,t,cnt,need))
    return bad
for r in [1,1.0001,0.999,2,3,0.5,math.sqrt(2),math.sqrt(3),1.5,1.1,1.2,1.3,(1+5**.5)/2,10,0.1]:
    b=test(r,600)
    print(r, len(b), b[:5])
