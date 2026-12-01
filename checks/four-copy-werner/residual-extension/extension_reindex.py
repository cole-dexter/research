"""Exhaust every entry of the extension and its two PT reductions in F3.

Each formula acts componentwise on F3^m. The tests below use all scalar
indices, distinct integer labels for the entries, and cyclotomic
coefficient pairs for the Fourier transform.
"""
from itertools import product


def check():
    d=3
    # Distinct tags distinguish all coefficient indices, with no symmetry assumed.
    def q(a,b,c,e):
        i,j=3*(a%3)+b%3,3*(c%3)+e%3
        return 9*i+j+1
    # All occur with a common normalization 1/d omitted below.
    def sigma(i,j,k,ip,jp,kp):
        if (i-j-k-ip+jp+kp)%3:return 0
        return q(i-j,i-k,ip-jp,ip-kp)
    for i,j,k,ip,jp,kp in product(range(d),repeat=6):
        ta,tb=(i+j-k)%3,(ip+jp-kp)%3
        a,b,ap,bp=(i-k)%3,(j-k)%3,(ip-kp)%3,(jp-kp)%3
        expected=q(ap-b,a,a-bp,ap) if ta==tb else 0
        assert sigma(i,jp,k,ip,j,kp)==expected
        if (i+j+k-ip-jp-kp)%3:
            assert sigma(ip,j,k,i,jp,kp)==0
    for s,t,x,xp in product(range(d),repeat=4):
        direct=[0]*3;joined=[0]*3
        for r,rp in product(range(d), repeat=2):
            j,k=(r+x)%3,(s+r-x)%3
            jp,kp=(rp+xp)%3,(s+rp-xp)%3
            direct[t*(rp-r)%3]+=sigma(rp,j,k,r,jp,kp)
        for w in range(d):
            joined[t*w%3]+=d*q(w-x,w+x-s,-w-xp,-w+xp-s)
        assert direct==joined
    for u,v in product(range(d),repeat=2):
        direct=[0]*3;joined=[0]*3
        for y,yp,k in product(range(d),repeat=3):
            direct[v*(yp-y)%3]+=sigma(y+u,y,k,yp+u,yp,k)
        for b,bp in product(range(d),repeat=2):
            joined[v*(bp-b)%3]+=d*q(u,b,u,bp)
        assert direct==joined
    print("All scalar physical entries, PT blocks and marginal Weyl phases agree.")


if __name__=='__main__':
    check()
