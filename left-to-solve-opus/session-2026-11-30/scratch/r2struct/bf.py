from cf import c_pe
def cubes(n): return len({pow(x,3,n) for x in range(n)})
for p,E in [(2,10),(5,6),(11,4),(17,3),(23,3)]:
    for e in range(1,E+1):
        assert cubes(p**e)==c_pe(p,e),(p,e)
print("bf ok")
