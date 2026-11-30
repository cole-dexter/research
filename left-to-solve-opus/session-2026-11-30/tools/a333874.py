N=3*10**7
import array
spf=array.array('i',[0])*(N+2)
f=array.array('q',[1])*(N+2)
# compute f(n)=prod (p-1) over distinct primes via sieve
primes=[]
for i in range(2,N+2):
    if spf[i]==0:
        spf[i]=i
        for j in range(i,N+2,i):
            if spf[j]==0: spf[j]=i
            f[j]*= (i-1)
cnt=0;bad=[]
for k in range(2,N+1):
    if f[k]==f[k+1]:
        cnt+=1
        if f[k]%12: bad.append((k,f[k])); print('counter',k,f[k],flush=True)
print('pairs',cnt,'bad',bad[:5])
