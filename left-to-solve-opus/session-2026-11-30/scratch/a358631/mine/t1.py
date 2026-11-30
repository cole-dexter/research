from lean import *
from math import factorial
data=[1,1,2,3,1,4,5,1,6,11,6,1,6,7,1,12,20,9,1,18,26,9,1,24,50,35,10,1,8,9,1,18,29,12,1,30,41,12,1,48,94,59,14,1,36,47,12,1,72,130,71,14,1,96,154,71,14,1,120,274,225,85,15,1,10,11,1,24,38,15,1,42]
out=[]
n=0
while len(out)<len(data):
    for k in range(1,wt(n)+3): out.append(T(n,k))
    n+=1
print(out[:len(data)]==data)
# A347205 check from b-file data
s=[1,1,2,1,3,2,3,1,4,3,5,2,6,3,4,1,5,4,7,3,9,5,7,2,10,6,9,3,10,4,5,1,6,5,9,4,12,7,10,3,14,9,14,5,16,7,9,2,15,10,16,6,19,9,12,3,20,10,14,4,15,5,6,1,7,6,11,5,15,9,13,4,18,12,19,7,22,10,13]
print([A347205(i) for i in range(len(s))]==s)
print(A052852(10))
# conj checks
bad=0
N=1<<12
for n in range(N):
    w=wt(n)
    if T(n,1)!=factorial(w+1)*A347205(n): bad+=1; print('c1',n)
    if sum((-1)**k*T(n,k) for k in range(1,w+3))!=0: bad+=1; print('c2',n)
    for m in range(6):
        if sum(m**(i-1)*T(n,i) for i in range(1,w+3)) != factorial(w+1)*A347205(2**m*(2*n+1)): bad+=1; print('c4',n,m)
print('bad',bad)
a52=A052852(20)
for n in range(13):
    S=sum(sum(T(k,j) for j in range(1,wt(k)+3)) for k in range(2**n))
    print(n,S,2*a52[n+1],S==2*a52[n+1])
