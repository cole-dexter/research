# closed forms
def c_pe(p,e):
    # formula: 1 + sum_{3i<e} phi(p^(e-3i))
    s=1
    i=0
    while 3*i<e:
        k=e-3*i
        s+= p**k - p**(k-1)
        i+=1
    return s
def alpha(p,e):
    return sum(p**k for k in range(e) if k%3==(e-1)%3)
def beta(p,e):
    return sum(p**k for k in range(e) if k%3!=(e-1)%3)
def Ep(p,e):
    r=e%3
    return {1:p*p+p,2:p*p+1,0:p+1}[r]
if __name__=="__main__":
    for p in [2,5,11,17,23]:
        for e in range(1,15):
            D=p*p+p+1
            c=c_pe(p,e)
            assert D*c==p**(e+2)+Ep(p,e)
            assert c==1+(p-1)*alpha(p,e)
            assert p**e-c==(p-1)*beta(p,e)
    print("ok")
