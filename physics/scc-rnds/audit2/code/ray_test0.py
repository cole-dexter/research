import time
from core import *
c=consts()
th=3*arb.pi()/8
prof=Profile([(0.0,None,const_piece(th))])
t=time.time()
def stopL(sig,r): return in_disc(r,RP,Q_(1,100))
def stopR(sig,r): return in_disc(r,RC,Q_(1,50))
sL,sigL,rL=integrate(prof,-1,c['rP'],stopL)
print(len(sL),sigL,rL, time.time()-t)
sR,sigR,rR=integrate(prof,+1,c['rP'],stopR)
print(len(sR),sigR,rR, time.time()-t)
print(slit_check(sL,RP,Q_(1,20),Q_(1,100)))
print(slit_check(sR,RC,Q_(1),Q_(1,50)))
