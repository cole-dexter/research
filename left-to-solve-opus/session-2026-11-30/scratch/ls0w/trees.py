import sys
def _next_rooted_tree(predecessor, p=None):
    if p is None:
        p = len(predecessor) - 1
        while predecessor[p] == 1:
            p -= 1
    if p == 0:
        return None
    q = p - 1
    while predecessor[q] != predecessor[p] - 1:
        q -= 1
    result = list(predecessor)
    for i in range(p, len(result)):
        result[i] = result[i - p + q]
    return result
def _split_tree(layout):
    one_found = False
    m = None
    for i in range(len(layout)):
        if layout[i] == 1:
            if one_found:
                m = i; break
            else:
                one_found = True
    if m is None: m = len(layout)
    left = [layout[i] - 1 for i in range(1, m)]
    rest = [0] + [layout[i] for i in range(m, len(layout))]
    return (left, rest)
def _next_tree(candidate):
    left, rest = _split_tree(candidate)
    left_height = max(left); rest_height = max(rest)
    valid = rest_height >= left_height
    if valid and rest_height == left_height:
        if len(left) > len(rest): valid = False
        elif len(left) == len(rest) and left > rest: valid = False
    if valid: return candidate
    p = len(left)
    new_candidate = _next_rooted_tree(candidate, p)
    if candidate[p] > 2:
        new_left, new_rest = _split_tree(new_candidate)
        new_left_height = max(new_left)
        suffix = range(1, new_left_height + 2)
        new_candidate[-len(suffix):] = suffix
    return new_candidate
def edges(layout):
    E=[]; stack=[]
    for i in range(len(layout)):
        il=layout[i]
        if stack:
            j=stack[-1]
            while layout[j]>=il:
                stack.pop(); j=stack[-1]
            E.append((i,j))
        stack.append(i)
    return E
def trees(order):
    layout = list(range(order // 2 + 1)) + list(range(1, (order + 1) // 2))
    while layout is not None:
        layout = _next_tree(layout)
        if layout is not None:
            yield edges(layout)
            layout = _next_rooted_tree(layout)
n=int(sys.argv[1])
c=0
out=open(f"trees{n}.txt","w")
for E in trees(n):
    c+=1
    out.write(" ".join(f"{a} {b}" for a,b in E)+"\n")
print(n,c)
