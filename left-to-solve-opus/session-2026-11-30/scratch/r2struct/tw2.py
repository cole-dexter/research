from cf import c_pe, alpha, beta
from math import gcd
import sys
a,b,PM,QM=int(sys.argv[1]),int(sys.argv[2]),int(sys.argv[3]),float(sys.argv[4])
ct=0; ex=[]
for p in range(2,PM):
    ap,bp,Cp=alpha(p,a),beta(p,a),c_pe(p,a)
    for q in range(p+1,int(p**QM)+3):
        aq,bq,Cq=alpha(q,b),beta(q,b),c_pe(q,b)
        g=gcd(p-1,q-1)
        Q=p**a*q**b; d=Q-Cp*Cq
        if d%g: print("g does not divide d",p,q)
        T=d//g
        N1=p**a*ap*bq-aq*bp
        if (2*N1)%T==0:
            ct+=1; ex.append((p,q,2*N1//T))
print(a,b,ct,ex[:40])
