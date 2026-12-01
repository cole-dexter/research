import numpy as np
def tri(a,b): return np.array([[0.,0.],[1.,0.],[a,b]])
def bary(P,x):
    A=np.array([[P[0,0],P[1,0],P[2,0]],[P[0,1],P[1,1],P[2,1]],[1,1,1.]])
    return np.linalg.solve(A,np.array([x[0],x[1],1.]))
def geom(P,x):
    d=x[None,:]-P; r=np.linalg.norm(d,axis=1); u=d/r[:,None]; return bary(P,x),r,u
def Phi(P,x):
    l,r,u=geom(P,x); return l*r**3
def gradV(P,z,x):
    d=x[None,:]-P; r=np.linalg.norm(d,axis=1); return -(z[:,None]*d/r[:,None]**3).sum(0)
def hessV(P,z,x):
    d=x[None,:]-P; r=np.linalg.norm(d,axis=1); H=np.zeros((2,2))
    for i in range(3): H+=z[i]*(3*np.outer(d[i],d[i])/r[i]**5-np.eye(2)/r[i]**3)
    return H
def mcomplex(P,x):
    l,r,u=geom(P,x); return (l*(u[:,0]+1j*u[:,1])**2).sum()
def detM(P,x):
    l,r,u=geom(P,x); M=sum(l[i]*np.outer(u[i],u[i]) for i in range(3)); return np.linalg.det(M),M
