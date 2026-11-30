def G(p,q):
    return (2*p**8-2*p**7-2*p**6-3*p**5*q+5*p**5-3*p**4*q**2+3*p**4*q-3*p**4-2*p**3
            +3*p**2*q**2-5*p**2*q+3*p**2-3*p*q**2+3*p*q-p-2*q**3+3*q**2+q+3)
# local obstruction search: modulus n, residues p,q with p≡q≡5 mod 6 compatible
for n in [2,3,4,5,7,8,9,12,16,18,24,27,32,36,48,72,7*6,11*6,13*6,25*6,49*6]:
    ok=[]
    for a in range(n):
        for b in range(n):
            # compatibility with p≡q≡5 mod 6: need a≡5 mod gcd(n,6)
            from math import gcd
            g=gcd(n,6)
            if a%g!=5%g or b%g!=5%g: continue
            if G(a,b)%n==0: ok.append((a,b))
    print(n,len(ok))
