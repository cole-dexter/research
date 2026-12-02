import numpy as np, sys, time
import exp_c2 as C, exp_c3 as C3
# (1) hierarchical 2+2 family, equal masses: two circular binaries of separation eps on a circular outer orbit of separation 1 (no optimisation)
m=np.ones(4); iu=np.triu_indices(4,1)
print('2+2 hierarchical, equal masses, no optimisation: eps, std(I)/I, shape variation, ratio')
for eps in (0.3,0.2,0.1,0.05):
    X=np.array([[-0.5-eps/2,0],[-0.5+eps/2,0],[0.5-eps/2,0],[0.5+eps/2,0]])
    vo=np.sqrt(4.0/1.0)/2   # outer: two masses 2 at distance 1: each moves with speed sqrt(G*Mtot/d)/2
    vi=np.sqrt(2.0/eps)/2   # inner binary relative speed sqrt(2/eps), each half
    V=np.array([[0,-vo-vi],[0,-vo+vi],[0,vo-vi],[0,vo+vi]])
    T=4*np.pi/np.sqrt(4.0)*1.0   # two outer periods (omega_out = sqrt(Mtot/d^3)=2)
    Y,ok=C.integrate(np.concatenate([X.ravel(),V.ravel()]),m,T,2000,1e-11,4000000)
    Xs=Y[:,:8].reshape(2000,4,2); Xs=Xs-Xs.mean(1,keepdims=True); I=(Xs**2).sum((1,2)); R=np.sqrt(((Xs[:,iu[0],:]-Xs[:,iu[1],:])**2).sum(-1))
    sI=I.std()/I.mean(); sR=np.sqrt(np.mean((R.std(0)/R.mean(0))**2)); print('   %.2f  %.3e  %.3e  %.3e  ok=%s'%(eps,sI,sR,sI/sR,ok))
sys.stdout.flush()
# (2) optimisation from small perturbations of the square / of the polygon for masses 1,2,3,4
B=float(sys.argv[1])
C3.search([1.,1.,1.],0.1,11,'n=3 control (amp 0.12, T=6)',B*0.5,T=6.0,amp=0.12)
C3.search([1.,1.,1.,1.],0.1,12,'n=4 equal (amp 0.12, T=6)',B,T=6.0,amp=0.12)
