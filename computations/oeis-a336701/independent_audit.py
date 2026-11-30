from collections import Counter
from fractions import Fraction
from math import gcd, isqrt
from pathlib import Path
import sys

B=int(sys.argv[1]) if len(sys.argv)>1 else 400000
def odd(m):
    assert m>0
    return m//(m&-m)
def val(m):
    assert m>0
    return (m&-m).bit_length()-1
def exponent(pp,p):
    e=0
    while pp%p==0:
        pp//=p;e+=1
    return e if pp==1 else 0

def reconstruct(L,Z,C):
    D=Z-L
    if not L<Z or 2*Z>=3*L or not 0<C<L:
        return set()
    options=set()
    quo,rem=divmod(L-C,D)
    if not rem and quo>=3 and quo%2:
        options.add((quo,1))
    p=(L+D-1)//D
    if p>=3 and p%2:
        den=L-D*(p-1)
        assert den>0
        v,r=divmod(L+C*(p-1),den)
        if r==0 and v>=p*p:
            e=exponent(v,p)
            if e:options.add((p,e))
    return options

def check_inverse():
    controls=0;sizes=Counter()
    for p in (3,5,7,11,13,17,19,23,29,31):
        for e in range(1,15):
            power=p**e
            short=(power-1)//(p-1)
            for w in (1,2,3):
                v=val(short+power)
                C=2**(v+w)-2**v
                # Choose L on the exact congruence class forcing D to be a natural number.
                L=(C*pow(short,-1,power))%power+(C+2)*power
                D=(L*short-C)//power
                assert D*power==L*short-C
                Z=L+D
                assert (p,e) in reconstruct(L,Z,C),(p,e,C,L,D)
                controls+=1;sizes[e]+=1
    print('inverse synthetic positives:',controls,'all P=3..31, e=1..14 and w=1..3 represented')

def check_range():
    sigma=[0]*(B+1)
    for divisor in range(1,B+1):
        for n in range(divisor,B+1,divisor):
            sigma[n]+=divisor
    spf=[0]*(B+1)
    for p in range(2,B+1):
        if spf[p]==0:
            for n in range(p,B+1,p):
                if spf[n]==0:spf[n]=p
    count=Counter();hits=[]
    for k in range(2,B+1,2):
        x=k&-k;h=k//x
        T=odd(sigma[h]); V=val(sigma[h])
        actual=(odd(1+odd(sigma[k]))==1+k)
        assert odd(sigma[k])==(2*x-1)*T
        assert actual == any((2*x-1)*T+1==(k+1)*2**w for w in range(1,(2*T//h).bit_length()+1))
        if actual:hits.append(k)
        if V>=2:
            count['V>=2']+=1;assert not actual;continue
        if V==0:
            assert isqrt(h)**2==h;count['V=0']+=1;continue
        u=h;f=[]
        while u>1:
            p=spf[u];e=0
            while u%p==0:u//=p;e+=1
            if e%2:f.append((p,e))
        assert len(f)==1
        p,e=f[0]; b=h//p**e; c=odd(sigma[b]); L=(2*x-1)*c
        assert isqrt(b)**2==b and gcd(p,b)==1
        count['e=1' if e==1 else 'e>=3']+=1
        ok=False
        for m in range(2,8):
            Z=2**m*x*b;C=2**m-2 # v=1 in this branch
            pairs=reconstruct(L,Z,C)
            assert ((p,e) in pairs)==(Z*p**e==L*(p**(e+1)-1)//(p-1)-C)
            ok |= (p,e) in pairs
        assert actual==ok
    assert sum(count.values())==B//2 and not hits
    print('direct divisor-sum vs reconstructed search to',B,'matches:',dict(count),'witnesses',hits)

if __name__=='__main__':
    check_inverse();check_range()
