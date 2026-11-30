import sys; sys.path.insert(0,'/tmp/claude-0/wf/scratch/r2joint')
from base2 import *
import random
# closed form check
for p in [2,5,11,17,23,29]:
    for e in range(1,15):
        assert Dp(p)*c_pp(p,e)==p**(e+2)+eps(p,e)
print('closed form ok')
# identity check with rational X
ps=[5,11,17,23,29,41,47,53,59,71,83,89,101,107,113]
for trial in range(2000):
    p,q=random.sample(ps,2)
    a=random.randint(2,9); b=random.randint(2,9)
    u=p**a; v=q**b; cu=c_pp(p,a); cv=c_pp(q,b)
    Q=u*v; d=Q-cu*cv
    X=Fr(2*(Q-1),d); s=X-2
    eu=eps(p,a); ev=eps(q,b)
    L=s*Dp(p)*Dp(q)-X*p*p*q*q
    Zv=s*u*(q+1)-(X*cu-s*u)*q*q
    Zu=s*v*(p+1)-(X*cv-s*v)*p*p
    assert Zv*v==X*cu*ev-2*Dp(q)
    assert Zu*u==X*cv*eu-2*Dp(p)
    assert Zv*Dp(p)==L*u-X*q*q*eu
    assert Zu*Dp(q)==L*v-X*p*p*ev
    assert Zu*Zv+2*L==s*X*eu*ev, (p,q,a,b)
    M=2*p*p-s*(p+1)
    assert L==s*Dp(p)*(q+1)-M*q*q
print('identities ok')
