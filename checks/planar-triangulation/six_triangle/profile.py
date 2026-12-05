from math import isqrt

def budget(gmax):
    E = [0]
    for g in range(1, gmax+1):
        a = [E[-1]]
        for u in range(1, g+1):
            c=(4,5,6,7,7,8)[min(u,6)-1]
            if g-c>=u:
                a.append(u+E[g-c])
        E.append(max(a))
    return E

def require(h):
    if not h:
        raise ValueError('failed')
if __name__=='__main__':
    E=budget(85)
    require(all(14*(E[g]-1)<=g*(g-7) for g in range(13,86)))
    require(E[12]==6)
    alltests=0
    for n in range(3,20):
        for i in range(n-2):
            f=lambda m: next(g for g,e in enumerate(E) if e>=m)
            x=f(n); y=max(f(i), n-i+(3 if n<=4 else 4))
            require(x+y>=7 and (x+y-7)**2>=28*(n+i-2))
            alltests+=1
    print('E(0..20)', E[:21])
    print('All',alltests,'small companion counts checked')
