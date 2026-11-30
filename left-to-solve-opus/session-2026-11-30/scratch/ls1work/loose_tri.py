import itertools, sys
sys.path.insert(0, '/tmp/claude-0/wf/scratch/ls1work')
from sat import solve
N = int(sys.argv[1]); k = 3
trip = list(itertools.combinations(range(N), 3))
idx = {t:i+1 for i,t in enumerate(trip)}
def T(*a): return idx[tuple(sorted(a))]
cyc = set()
# loose triangle: f0..f5 injective, edges {f0,f1,f2},{f2,f3,f4},{f4,f5,f0}
for f in itertools.permutations(range(N), 6):
    e = frozenset([T(f[0],f[1],f[2]), T(f[2],f[3],f[4]), T(f[4],f[5],f[0])])
    cyc.add(e)
clauses = []
for e in cyc:
    e = list(e)
    clauses.append([x for x in e])      # not all false
    clauses.append([-x for x in e])     # not all true
print("vars", len(trip), "triangles", len(cyc))
sol = solve(len(trip), clauses)
if sol is None: print("UNSAT: every coloring of K_%d^(3) has mono loose triangle" % N)
else:
    red = [trip[i-1] for i in range(1, len(trip)+1) if sol[i] == 1]
    print("SAT coloring found; true-colored triples:", red)
