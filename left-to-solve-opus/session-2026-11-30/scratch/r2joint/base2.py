from fractions import Fraction as Fr
def c_pp(p,e):
    s=1;k=e
    while k>0:
        s+=p**k-p**(k-1); k-=3
    return s
def eps(p,e):
    r=e%3
    return {1:p*p+p,2:p*p+1,0:p+1}[r]
def Dp(p): return p*p+p+1
