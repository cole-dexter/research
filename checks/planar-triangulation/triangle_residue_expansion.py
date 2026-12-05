"""Integer replay for directed residue expansion and a sparse physical triangle."""
from itertools import combinations, product


def abstract_checks():
    cuts = profiles = 0
    for size in (1, 3, 5, 7):
        for directions in product((0,1), repeat=(size-1)//2):
            shifts = {0}
            shifts.update(j if v else size-j for j,v in enumerate(directions,1))
            for count in range(1,size+1):
                for sites in combinations(range(size),count):
                    reach = {(s+v) % size for s in sites for v in shifts}
                    assert 2*len(reach) >= size+count
                    cuts += 1
            for levels in product((0,1,5), repeat=size):
                # A level n encodes x=n(n+1)/2 and doubled radius 2n+1.
                x = [n*(n+1)//2 for n in levels]
                rad = [2*n+1 for n in levels]
                y = [max(x[(j-v)%size] for v in shifts) for j in range(size)]
                for j,n in enumerate(levels):
                    if n:
                        y[j] = max(y[j], x[j]+n+1)
                total = sum(max(0, y[j]-x[j]-n-1) for j,n in enumerate(levels))
                var_num = size*sum(r*r for r in rad)-sum(rad)**2
                assert var_num <= 4*size*size+24*size*total
                profiles += 1
    print(f"Verified {cuts} directed cuts and {profiles} median-variance profiles.")


def physical_example():
    d,l,a = 101,64,4
    filled = {(0,0),(1,0),(a,d)}
    large = {(0,0),(l,0),(l*a,l*d)}
    radii_twice = [1]
    for j in range(1,d):
        alpha = ((a-1)*j % d, -a*j % d, j)
        index = sum(alpha)//d
        x0,y0 = (alpha[1]+a*alpha[2])//d, j
        if index == 1:
            filled.add((x0,y0))
            radii_twice.append(1)
            continue
        assert index == 2 and min(alpha)>0
        n = l-index
        sites = [(x0+v+a*w,y0+d*w) for v in range(n+1) for w in range(n-v+1)]
        large.update(sites[:1176])
        radii_twice.append(97)
    assert len(filled) == 53 and len(large) == 58803
    assert sum(radii_twice)>36*d and radii_twice.count(1) == 51
    output = {(x+v,y+w) for x,y in large for v,w in filled}
    def tau(points,scale):
        boundary = count_inside = 0
        for x,y in points:
            coords = (d*scale-d*x+(a-1)*y,d*x-a*y,y)
            assert min(coords)>=0
            if min(coords)==0:
                boundary += 1
            else:
                count_inside += 1
        return boundary+2*count_inside-2
    t,T,tout = tau(filled,1),tau(large,l),tau(output,l+1)
    assert t==d and T==117601
    slope = tout-t-T
    assert slope>=0 and slope*slope>=4*t*T
    print(f"Physical triangle counts {t}, {T}, {tout}; squared surplus {slope*slope-4*t*T}.")


if __name__ == "__main__":
    abstract_checks()
    physical_example()
