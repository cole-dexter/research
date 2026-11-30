from sympy import isprime, divisors
bad=[]
for m in range(1,300001):
    ok=all(isprime(x*x+2*(m//x)**2) for x in divisors(m))
    if ok:
        if m in (1,3): continue
        if m%3==0 and isprime(m//3): continue
        bad.append(m); print('counter',m)
print('done',bad[:10])
