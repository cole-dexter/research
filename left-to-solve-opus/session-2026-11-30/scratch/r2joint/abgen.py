import sys
from math import gcd
sys.path.insert(0,'/tmp/claude-0/wf/scratch/r2joint')
from base2 import c_pp
def ab(p,e):
    al=sum(p**k for k in range(e) if (k-(e-1))%3==0)
    be=sum(p**k for k in range(e) if (k-(e-1))%3!=0)
    return al,be
a=int(sys.argv[1]); b=int(sys.argv[2]); N=int(sys.argv[3]); qmaxf=float(sys.argv[4]) if len(sys.argv)>4 else 3
cnt={'A':0,'B':0,'Ap':0,'Bp':0,'all':0}; ex={k:[] for k in cnt}
for p in range(2,N):
    u=p**a; al_u,be_u=ab(p,a); cu=c_pp(p,a); du=u-cu
    assert cu==1+(p-1)*al_u and du==(p-1)*be_u
    for q in range(2,int(qmaxf*p*p)+3):
        if q==p: continue
        v=q**b; al_v,be_v=ab(q,b); cv=c_pp(q,b); dv=v-cv
        d=u*v-cu*cv
        F=u*al_u*be_v-be_u*al_v; Fp=v*al_v*be_u-be_v*al_u
        A=(2*(p-1)*F)%d==0 and F!=0; B=(2*(q-1)*F)%d==0 and F!=0
        Ap=(2*(q-1)*Fp)%d==0 and Fp!=0; Bp=(2*(p-1)*Fp)%d==0 and Fp!=0
        for k,vv in (('A',A),('B',B),('Ap',Ap),('Bp',Bp),('all',A and B and Ap and Bp)):
            if vv:
                cnt[k]+=1
                if len(ex[k])<8: ex[k].append((p,q))
print(a,b,cnt); print(ex)
