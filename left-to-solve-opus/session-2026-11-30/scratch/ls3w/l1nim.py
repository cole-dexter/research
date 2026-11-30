import sys
N = int(sys.argv[1])
usedC = set([0]); usedD = set([0])
v = [(0,0,0)]
for n in range(N):
    x = 0
    while x in usedC: x += 1
    y = x+1
    while y in usedC or (y-x) in usedD: y += 1
    z = y+1
    while z in usedC or (z-y) in usedD: z += 1
    v.append((x,y,z))
    usedC |= {x,y,z}; usedD |= {y-x, z-y, z-x}
for n in [10,100,500,1000,2000,3000,N]:
    if n <= N:
        x,y,z = v[n]; print(n, v[n], x/n, y/n, z/n)
print(v[:15])
