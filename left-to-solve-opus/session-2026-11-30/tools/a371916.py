def zl(m): return int(str(m).replace('0','')) if m else 0
a=[1,1,1,1]
seen={}
for n in range(10**6):
    st=tuple(a[n:n+4])
    if st in seen:
        print('preperiod start',seen[st],'repeat at',n,'period',n-seen[st],'max',max(a)); break
    seen[st]=n
    a.append(zl(a[n]+a[n+1]+a[n+2]+a[n+3]))
else: print('no cycle', max(a))
