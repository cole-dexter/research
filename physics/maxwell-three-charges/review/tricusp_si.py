import numpy as np
def selfint(p):
    N=len(p); a=p; b=np.roll(p,-1,axis=0); d=b-a
    cr=lambda u,v:u[...,0]*v[...,1]-u[...,1]*v[...,0]
    A=a[:,None,:];D=d[:,None,:];C=a[None,:,:];E=d[None,:,:]
    den=cr(D,E); w=C-A
    with np.errstate(divide='ignore',invalid='ignore'):
        t=cr(w,E)/den; s=cr(w,D)/den
    hit=(t>0)&(t<1)&(s>0)&(s<1)
    i,j=np.nonzero(hit); k=(j-i)%N
    return int(((k>1)&(k<N-1)&(i<j)).sum())
