"""Actual sums and two shared-difference graphs in the cyclic-interface example."""
from itertools import product


def sums(left,right):
    return {(x+u,y+v) for x,y in left for u,v in right}


def differences(points):
    return {(x-u,y-v) for x,y in points for u,v in points}


def connected(points,steps):
    seen = {next(iter(points))}
    while True:
        enlarged = seen | (sums(seen,steps) & points)
        if enlarged == seen:
            return seen == points
        seen = enlarged


def run():
    d, p, width, offset = 11, 5, 6, 16
    shifts = []
    for j in range(d):
        height = p*j-d*max(0,j-6)
        shifts.append({(offset*j+x,height) for x in range(width+1)})
    a = set.union(*shifts)
    outer = set(product(range(width+1), [0,d]))
    middle = {(offset+x,p) for x in range(width+1)}
    b = outer | middle
    interfaces = [
        sums(shifts[j],middle) & sums(shifts[(j+1)%d],outer)
        for j in range(d)
    ]
    sizes = list(map(len,interfaces))
    assert sizes == [2*width+1]*(d-1)+[0]
    assert connected(a,differences(b)) and connected(b,differences(a))
    cut = {}
    for j,sites in enumerate(shifts):
        for value,rows in ((0,outer),(1,middle)):
            for point in sums(sites,rows):
                labels = cut.setdefault(point,set())
                labels.add(j+value)
    assert all(len(values)==1 for values in cut.values())
    assert len(a)==77 and len(b)==21 and len(cut)==len(sums(a,b))
    print(f"Sizes {len(a)}, {len(b)}; interface counts {sizes}; both graphs connected.")


if __name__ == "__main__":
    run()
