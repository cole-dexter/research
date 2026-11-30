# explore lemma R: Q squarefull, primes ≡ 2 mod 3. study F(Q)= (Q-1)/delta(Q) and the residues needed
from itertools import product
from fractions import Fraction
def c_pp(p,e):
    s=0;i=0
    while 3*i<e: s+=p**(e-3*i)-p**(e-3*i-1); i+=1
    return 1+s
ps=[2,5,11,17,23,29,41,47,53,59,71,83,89]
import math
res=[]
# two and three prime-power products with small exponents
def gen(maxQ):
    out=[]
    def rec(i,Q,c,parts):
        if Q>1: out.append((Q,c,tuple(parts)))
        for j in range(i,len(ps)):
            p=ps[j]; e=2
            while Q*p**e<=maxQ:
                rec(j+1,Q*p**e,c*c_pp(p,e),parts+[(p,e)]); e+=1
    rec(0,1,1,[]); return out
L=gen(10**14)
print('count',len(L))
hits=[]
for Q,c,parts in L:
    d=Q-c
    if (2*(Q-1))%d==0:
        hits.append(((2*(Q-1))//d-2,Q,parts))
print('integral (s,Q,parts):',[h for h in hits if len(h[2])>1][:20])
print('s=1 or odd prime≡1 mod 6:',[h for h in hits if h[0]==1 or (h[0]%6==1 and all(h[0]%k for k in range(2,int(h[0]**.5)+1)))])
