from math import gcd
def cpe(p,e):
    # c(p^e) for p = 2 mod 3
    t=1
    i=0
    while 3*i<e:
        m=e-3*i
        t+=p**m-p**(m-1)
        i+=1
    return t
def Ep(p,e):
    r=e%3
    return {2:p*p+1,0:p+1,1:p*p+p}[r]
def Dp(p): return p*p+p+1
def delta(p,e): return p**e-cpe(p,e)
