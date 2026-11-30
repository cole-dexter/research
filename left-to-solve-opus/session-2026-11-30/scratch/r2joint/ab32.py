import sys
from math import gcd
N=int(sys.argv[1])
A=[];B=[];AB=[]
for p in range(2,N):
    C=p**3-p**2+1
    for q in range(2,2*p*p+2):
        d=(p*p-1)*q*q+C*(q-1)
        F=p**5-(p+1)*q
        if F<=0: break
        a=(2*(p-1)*F)%d==0
        b=(2*(q-1)*F)%d==0
        if a: A.append((p,q))
        if b: B.append((p,q))
        if a and b: AB.append((p,q))
print(len(A),len(B),len(AB))
print('A',A[:30]); print('B',B[:30]); print(AB)
