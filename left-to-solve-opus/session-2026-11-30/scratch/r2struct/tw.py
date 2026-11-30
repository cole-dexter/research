from cf import c_pe, alpha, beta
from math import gcd, isqrt
import sys
a,b,PM=int(sys.argv[1]),int(sys.argv[2]),int(sys.argv[3])
ct=cw=both=0; ex=[]
for p in range(3,PM):
    ap,bp,Cp=alpha(p,a),beta(p,a),c_pe(p,a)
    qmax=int(1.5*(2*p**(a+1))**0.5)+3
    for q in range(p+1,qmax):
        aq,bq,Cq=alpha(q,b),beta(q,b),c_pe(q,b)
        g=gcd(p-1,q-1)
        Q=p**a*q**b; d=Q-Cp*Cq
        T=d//g
        N1=p**a*ap*bq-aq*bp; N2=q**b*aq*bp-ap*bq
        it=(2*N1)%T==0; iw=(2*N2)%T==0
        ct+=it; cw+=iw
        if it and iw:
            both+=1; ex.append((p,q,2*N1//T,2*N2//T))
print(a,b,"t-int",ct,"w-int",cw,"both",both,ex[:10])
