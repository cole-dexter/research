def c_pe(p,e):
    tot=1;i=0
    while 3*i<e:
        m=e-3*i
        tot+=p**m-p**(m-1)
        i+=1
    return tot
def c_brute(n):
    return len({pow(x,3,n) for x in range(n)})
