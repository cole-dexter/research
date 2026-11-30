def v(n,l):
    if n==0: return 999
    k=0
    while n%l==0: n//=l;k+=1
    return k
cnt=0;tot=0;ex=[]
for p in range(3,400,2):
    for q in range(p+2,400,2):
        Q=p*p*q*q; d=(p-1)*q*q+(p*p-p+1)*(q-1)
        assert d==Q-(p*p-p+1)*(q*q-q+1)
        tot+=1
        if v(d,2)==v(Q-1,2)+1:
            cnt+=1
            if len(ex)<10: ex.append((p,q,v(d,2),v(Q-1,2)))
print(cnt,tot,ex)
