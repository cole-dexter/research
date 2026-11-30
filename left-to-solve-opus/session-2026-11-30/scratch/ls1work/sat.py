# minimal DPLL SAT solver with unit propagation and watched-literal-free simple implementation
import sys
sys.setrecursionlimit(100000)
def solve(nvars, clauses):
    # clauses: list of lists of nonzero ints
    assign = [0]*(nvars+1)
    occ = {}
    for ci,c in enumerate(clauses):
        for l in c:
            occ.setdefault(l, []).append(ci)
    trail = []
    def value(l):
        v = assign[abs(l)]
        if v == 0: return 0
        return v if l > 0 else -v
    def propagate(lits):
        stack = list(lits)
        while stack:
            l = stack.pop()
            if value(l) == 1: continue
            if value(l) == -1: return False
            assign[abs(l)] = 1 if l > 0 else -1
            trail.append(abs(l))
            for ci in occ.get(-l, []):
                c = clauses[ci]
                unassigned = None; nun = 0; sat = False
                for x in c:
                    vx = value(x)
                    if vx == 1: sat = True; break
                    if vx == 0:
                        nun += 1; unassigned = x
                if sat: continue
                if nun == 0: return False
                if nun == 1: stack.append(unassigned)
        return True
    def undo(n):
        while len(trail) > n:
            assign[trail.pop()] = 0
    # initial units
    units = [c[0] for c in clauses if len(c) == 1]
    if not propagate(units): return None
    def choose():
        # pick var appearing in most unsatisfied clauses (cheap: first unassigned)
        best = None; bs = -1
        for v in range(1, nvars+1):
            if assign[v] == 0:
                s = len(occ.get(v, [])) + len(occ.get(-v, []))
                if s > bs: bs = s; best = v
        return best
    def rec():
        v = choose()
        if v is None: return True
        for lit in (v, -v):
            n = len(trail)
            if propagate([lit]) and rec(): return True
            undo(n)
        return False
    if rec():
        return [assign[v] for v in range(nvars+1)]
    return None
