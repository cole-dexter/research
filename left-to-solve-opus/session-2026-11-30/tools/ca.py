import sys
def run(code,T):
    on={(0,0)}; hist=[on]
    for t in range(T):
        cand=set()
        for (i,j) in on:
            for d in [(0,0),(1,0),(-1,0),(0,1),(0,-1)]: cand.add((i+d[0],j+d[1]))
        new=set()
        # cells far away: all-off background with 0 neighbors -> bit 0 of code
        if code&1: raise SystemExit('background turns on')
        for (i,j) in cand:
            c=(i,j) in on; s=sum(((i+a,j+b) in on) for a,b in [(1,0),(-1,0),(0,1),(0,-1)])
            if (code>>(int(c)+2*s))&1: new.add((i,j))
        on=new; hist.append(on)
    return hist
for code in [137,541,782]:
    h=run(code,60)
    print('code',code,'sizes',[len(x) for x in h[:40]])
