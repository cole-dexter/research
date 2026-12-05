"""Exact base windows for the determinant-seven joint growth recurrence."""
def need(ok, msg):
    if not ok:
        raise ArithmeticError(msg)
def cost(w):
    return (7,8,9,10,11,12,13,13,14)[min(w,9)-1]
def target(g):
    return (g*g-14*g+105)//28
off=(1,0,1,0,0,-1,-1,0,-1,-1,0,0,1,0)
E=[0]
for g in range(1,76):
    cs=[(0,E[-1])]+[(w,w+E[g-cost(w)]) for w in range(1,g) if w+cost(w)<=g]
    E.append(max(z for _,z in cs))
    choices=[w for w,z in cs if z==E[g]]
    if g>=14:
        need(E[g]==target(g)+off[g%14],g)
    if E[g]>target(g):
        want={12:3,14:4,16:5}.get(g,g-14)
        need(choices==[want],(g,choices))
    if g>=24:
        need(choices==[g-14],g)
print("Checked budgets 0 through 75, all offsets and forced violating transitions.")
