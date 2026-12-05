from itertools import count
from math import isqrt

def check():
    largest=31
    seg=[]
    for w in count():
        for x in range(w,-1,-1):
            if (w-x)%3:
                continue
            s=(w-x)//3
            for y in range(s,-1,-1):
                seg.append((x,y,s-y))
        if len(seg)>=largest:break
    simple=seg[:6]
    if simple!=[(0,0,0),(1,0,0),(2,0,0),(3,0,0),(0,1,0),(0,0,1)]:
        raise ArithmeticError("ordering error")
    shadow=set()
    G=[0]
    for n,(x,y,z) in enumerate(seg[:largest],1):
        shadow.update((x+a,y+b,z+c) for a,b,c in simple)
        G.append(len(shadow)-n)
    for k,t in ((2,6),(3,7)):
        cases=0
        for n in range(3,largest+1):
            for i in range(n-2):
                h=2 if k==2 else 3 if n==3 else 4
                v=G[n]+max(G[i],n-i+h)-t
                if v<0 or v*v<4*t*(n+i-2):
                    raise ArithmeticError((t,n,i,v))
                cases+=1
        print(f'{cases} cases pass for k={k}, tau={t}')
    for k,t in ((2,6),(3,7)):
        for n in range(3,10):
            h=2 if k==2 else 3 if n==3 else 4
            x=3+isqrt(8*n-1)
            v=x+n+h-t
            if v<0 or v*v<4*t*(n-2):
                raise ArithmeticError(('boundary',k,n,v))
    print('14 small boundary cases pass without any difference-rank restriction')
    print('G(1..31):', *G[1:])

if __name__=='__main__':
    check()
