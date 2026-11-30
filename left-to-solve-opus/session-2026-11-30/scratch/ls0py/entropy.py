import numpy as np, random, itertools
def dist(a,n,p):
    m=np.zeros(a[n]); 
    m0=np.zeros(a[0]); m0[0]=p; m0[1]=1-p
    cur=m0
    for k in range(n):
        off=a[k+1]-a[k]
        new=np.zeros(a[k+1])
        new[:a[k]]+=p*cur
        new[off:off+a[k]]+=(1-p)*cur
        cur=new
    return cur
def H(a,n,p):
    m=dist(a,n,p); m=m[m>0]
    return -(m*np.log(m)).sum()
ps=np.linspace(0,1,2001)
worst=(0,None)
random.seed(1)
def check(a,n):
    h=np.array([H(a,n,p) for p in ps])
    d2=h[2:]-2*h[1:-1]+h[:-2]
    return d2.max(), ps[1+d2.argmax()]
# exhaustive small offsets
cnt=0
for n in range(1,5):
    for offs in itertools.product(range(1,7),repeat=n):
        a=[2]
        for o in offs: a.append(a[-1]+o)
        mx,pp=check(a,n)
        if mx>worst[0]: worst=(mx,(a,n,pp)); print(worst)
print("done",worst)
