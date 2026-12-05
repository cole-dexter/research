"""Exact skipped-level example for the cut criterion. Python standard library."""
from fractions import Fraction


def require(test, message):
    if not test:
        raise ArithmeticError(message)


def cross(p,q,s):
    return (q[0]-p[0])*(s[1]-p[1])-(q[1]-p[1])*(s[0]-p[0])


def hull(points):
    def half(order):
        ret=[]
        for p in order:
            while len(ret)>1 and cross(ret[-2],ret[-1],p)<=0:
                ret.pop()
            ret.append(p)
        return ret[:-1]
    p=sorted(points)
    return half(p)+half(reversed(p))


def triangle(p):
    return {(x,y) for x in range(1+max(v[0] for v in p)) for y in range(1+max(v[1] for v in p))
            if all(cross(p[j-1],p[j],(x,y))>=0 for j in range(3))}


def interiors(points):
    p=hull(points)
    return {u for u in points if all(cross(p[j-1],p[j],u)>0 for j in range(len(p)))}


def output(a,b):
    return {(x+u,y+v) for x,y in a for u,v in b}


def components(a,b):
    differences={(x-u,y-v) for x,y in b for u,v in b}
    unseen=set(a)
    count=0
    while unseen:
        active=[unseen.pop()]
        while active:
            x,y=active.pop()
            nexts={(x+dx,y+dy) for dx,dy in differences} & unseen
            unseen-=nexts
            active.extend(nexts)
        count+=1
    return count


def collision_rank(A,B):
    a,b=sorted(A),sorted(B)
    representatives={}
    pivots={}
    for i,(x,y) in enumerate(a):
        for j,(u,v) in enumerate(b):
            label=x+u,y+v
            if label not in representatives:
                representatives[label]=i,j
                continue
            ii,jj=representatives[label]
            row=[Fraction(0)]*(len(a)+len(b))
            row[i]=row[len(a)+j]=Fraction(1)
            row[ii]=row[len(a)+jj]=Fraction(-1)
            for r in range(len(row)):
                if not row[r]:
                    continue
                if r not in pivots:
                    pivots[r]=[v/row[r] for v in row]
                    break
                k=row[r]
                row=[v-k*w for v,w in zip(row,pivots[r])]
    return len(pivots)


def main():
    A0=triangle([(0,0),(5,2),(1,6)])-{(2,2)}
    distant={(10,3)}
    A=A0|distant
    B=triangle([(0,0),(5,1),(2,6)])-{(2,2)}
    C=output(A,B)
    I,H,J=map(interiors,(A,B,C))
    n,m,i,k=map(len,(A,B,I,H))
    E=(len(C)-len(J))-(n-i)-(m-k)
    overlap=output(distant,B)&output(A0,B)
    rank=collision_rank(A,B)
    require(overlap=={(10,3)}, "one shared output")
    require(components(A,B)==components(B,A)==1, "two connected graphs")
    require(rank==n+m-4, "rigid labels on both sides")
    require(E==0 and min(i,k)>=4 and 2*len(overlap)<=m-k,"strict cut, outside small-interior cases")
    require({x for x,_ in A}==set(range(6))|{10},"skipped columns")
    print("n,i,m,k,|C|,I(C) =", (n,i,m,k,len(C),len(J)))
    print("Full collision rank =",rank,"; number of shared cut sums =",len(overlap),"; edge excess =",E)


if __name__=="__main__":
    main()
