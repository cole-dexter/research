"""Independent arithmetic check for the forced reset in OEIS A349576."""
from math import gcd

def rule(a,b): return (a+b)//gcd(a,b)+1
s=[1,5]
for i in range(1790):s.append(rule(s[-2],s[-1]))
a,b=s[1789:1791]
p=1226478438971
n=396555438619
def mm(a,b):
 return tuple(sum(a[2*i+k]*b[2*k+j] for k in range(2))%p for i in range(2) for j in range(2))
m=(1,0,0,1)
for bit in bin(n)[2:]:
 m=mm(m,m)
 if bit=='1':m=mm(m,(0,1,1,1))
print('matrix',m)
hit=((m[0]*(a+1)+m[1]*(b+1))%p, (m[2]*(a+1)+m[3]*(b+1))%p)
assert hit==(1,1)
print('shifted hit',hit)
