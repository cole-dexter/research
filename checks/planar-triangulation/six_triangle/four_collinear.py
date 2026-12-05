from bisect import bisect_left
def cap(g):
    return max([0]+[(r*(g-4))//2-2*(r*r//2)+(g-4*r-2)//3 for r in range((g-2)//4+1)])
e=[cap(g) for g in range(80)]
assert max(e[:13])==6
assert all(14*(e[g]-1)<=g*(g-7) for g in range(13,len(e)))
count=0
for n in range(3,20):
    for i in range(n-2):
        y=max(bisect_left(e,i),n-i+4)
        x=max(bisect_left(e,n),5,y+3)
        assert x+y>=7 and (x+y-7)**2>=28*(n+i-2)
        count+=1
print('small two-sided profiles:',count,'initial caps:',e[:16])
