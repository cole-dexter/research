# enumerate pinwheels: outer side s, hole h>=1, four oblongs
import sys
def ob(x,y):
    # return k if {x,y} = {k,k+1}
    if x>0 and y>0 and abs(x-y)==1: return min(x,y)
    return None
SMAX=int(sys.argv[1])
pw=[]
for s in range(4,SMAX+1):
    for a1 in range(1,s):
        for a2 in (a1-1,a1+1):
            if a2<=0 or a2>=s: continue
            A=ob(a1,a2)
            w=s-a1
            for b2 in (w-1,w+1):
                if b2<=0 or b2>=a2: continue
                B=ob(w,b2)
                h=a2-b2
                c1=s-a1-h
                if c1<=0: continue
                C=ob(c1,s-b2)
                if C is None: continue
                D=ob(s-c1,s-a2)
                if D is None: continue
                ks={A,B,C,D}
                if len(ks)<4: continue
                pw.append((s,h,tuple(sorted(ks)),(A,B,C,D)))
print(len(pw))
for p in pw[:40]: print(p)
import pickle; pickle.dump(pw,open('pinwheels.pkl','wb'))
