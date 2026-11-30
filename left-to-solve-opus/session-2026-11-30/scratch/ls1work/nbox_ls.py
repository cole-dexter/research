import itertools, random, sys, time
d = int(sys.argv[1]); target = int(sys.argv[2]); T = float(sys.argv[3]); seed = int(sys.argv[4])
random.seed(seed)
words = list(itertools.product((0,1,2), repeat=d)); n = len(words)
# distance via bit encoding
z = [sum(1<<i for i,c in enumerate(w) if c==0) for w in words]
o = [sum(1<<i for i,c in enumerate(w) if c==1) for w in words]
def dist(i,j): return bin((z[i]&o[j])|(o[i]&z[j])).count('1')
adj = [0]*n
for i in range(n):
    m = 0
    for j in range(n):
        if j != i:
            dd = dist(i,j)
            if 1 <= dd <= 2: m |= 1<<j
    adj[i] = m
print("built", flush=True)
best = 0; t0 = time.time()
while time.time() - t0 < T:
    C = []; Cmask = 0
    cand = (1<<n)-1  # vertices adjacent to all of C
    tabu = {}
    it = 0
    # missing-one counts
    miss = [0]*n
    while it < 20000 and time.time()-t0 < T:
        it += 1
        addable = [v for v in range(n) if (cand>>v)&1 and not (Cmask>>v)&1 and tabu.get(v,0) < it]
        if addable:
            v = random.choice(addable)
            C.append(v); Cmask |= 1<<v; cand &= adj[v]
        else:
            # swap: find vertex outside adjacent to all but one of C
            swaps = []
            for v in random.sample(range(n), min(n, 1500)):
                if (Cmask>>v)&1 or tabu.get(v,0) >= it: continue
                nonadj = Cmask & ~adj[v]
                if nonadj and nonadj & (nonadj-1) == 0:
                    swaps.append((v, nonadj.bit_length()-1))
            if not swaps:
                # drop random
                u = random.choice(C); C.remove(u); Cmask &= ~(1<<u); tabu[u] = it+10
            else:
                v,u = random.choice(swaps)
                C.remove(u); Cmask &= ~(1<<u); tabu[u] = it + 7
                C.append(v); Cmask |= 1<<v
            cand = (1<<n)-1
            for x in C: cand &= adj[x]
        if len(C) > best:
            best = len(C); print("best", best, round(time.time()-t0), flush=True)
            if best >= target:
                print([words[x] for x in C]); sys.exit()
print("final best", best)
