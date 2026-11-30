from sympy import n_order
def c_mod(p,e,M):
    tot=1;i=0
    while 3*i<e:
        m=e-3*i
        tot=(tot+pow(p,m,M)-pow(p,m-1,M))%M
        i+=1
    return tot%M
for M in [2**6*3**4*5**2*7**2*11*13, 2**10*3**6, 8*9*13*19*37]:
    for p in [17,23,29,41]:
        if M%p==0: continue
        L=n_order(p**3, M*(p**3-1))
        e=3*L
        Qm=pow(p,e,M); cm=c_mod(p,e,M)
        # check eq mod M for several s
        ok=all(((s+2)*(cm-1)-s*(Qm-1))%M==0 for s in [1,7,13,19,31])
        print(M,p,e,Qm,cm,ok)
        break
