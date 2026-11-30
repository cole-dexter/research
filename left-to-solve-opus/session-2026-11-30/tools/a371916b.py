def zl(m):
    s=str(m)
    return int(s.replace('0','')) if '0' in s else m
def f(s):
    a,b,c,d=s; return (b,c,d,zl(a+b+c+d))
x0=(1,1,1,1)
power=lam=1; tort=x0; hare=f(x0); steps=0
while tort!=hare and steps<4*10**8:
    if power==lam: tort=hare; power*=2; lam=0
    hare=f(hare); lam+=1; steps+=1
    if steps%50000000==0: print('steps',steps,max(hare),flush=True)
print('result', 'cycle len' if tort==hare else 'none', lam, steps, flush=True)
