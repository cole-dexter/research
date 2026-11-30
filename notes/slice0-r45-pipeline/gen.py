import sys, itertools, subprocess, os, random
G16A = 0xcb94e332f53ae143a3b6933356490b
G16B = 0xacb96354eb266b51b2b6553699403b
def edgeBit(mask,i,j): return (mask >> (j*(j-1)//2+i)) & 1
def symEdge(mask,i,j): return edgeBit(mask,i,j) if i<j else edgeBit(mask,j,i)
def cliques(mask,c,k,n):
    out=[]
    for comb in itertools.combinations(range(n),k):
        if all(edgeBit(mask,a,b)==c for a,b in itertools.combinations(comb,2)): out.append(comb)
    return out
def ramseyClauses(n,mask,g16):
    cls=[]
    for c,sizes in ((1,[(1,3),(2,2),(3,1)]),(0,[(1,4),(2,3),(3,2),(4,1)])):
        for sl,tl in sizes:
            ss=cliques(mask,c,sl,n); ts=cliques(g16,c,tl,16)
            for S in ss:
                for T in ts:
                    bits=0
                    for i in S:
                        for j in T: bits|=1<<(i*16+j)
                    cls.append((0,bits) if c else (bits,0))
    return cls
def auts(n,mask):
    # backtracking automorphisms
    res=[]
    def rec(p):
        k=len(p)
        if k==n: res.append(list(p)); return
        for v in range(n):
            if v in p: continue
            if all(symEdge(mask,p[i],v)==symEdge(mask,i,k) for i in range(k)):
                p.append(v); rec(p); p.pop()
    rec([])
    return res
def colOrder(n): return [(i,j) for j in range(16) for i in range(n)]
def symClauses(n,autsL,autsG,specs):
    nv=n*16; cls=[]
    for (ai,gi,d) in specs:
        al=autsL[ai]; ag=autsG[gi]
        pairs=[]
        dd=d
        for (i,j) in colOrder(n):
            if dd==0: break
            u=i*16+j; v=al[i]*16+ag[j]
            if u==v: continue
            pairs.append((u,v)); dd-=1
        prev=None
        for idx,(u,v) in enumerate(pairs):
            pneg = 0 if prev is None else (1<<prev)
            cls.append((1<<u, pneg|(1<<v)))
            if idx==len(pairs)-1: break
            e=nv; nv+=1
            cls.append((1<<e, pneg|(1<<u)|(1<<v)))
            cls.append(((1<<u)|(1<<v)|(1<<e), pneg))
            prev=e
    return cls,nv
def bits_of(x):
    r=[]; i=0
    while x:
        if x&1: r.append(i)
        x>>=1; i+=1
    return r
def write_cnf(path,cls,nv):
    with open(path,'w') as f:
        f.write('p cnf %d %d\n'%(nv,len(cls)))
        for p,n in cls:
            f.write(' '.join([str(v+1) for v in bits_of(p)]+[str(-(v+1)) for v in bits_of(n)])+' 0\n')
def resStep(c1,c2):
    p1,n1=c1; p2,n2=c2
    d1=p1&n2; d2=n1&p2
    if d2==0:
        if d1!=0 and d1&(d1-1)==0: return ((p1|p2)^d1,(n1|n2)^d1)
        return None
    if d1==0 and d2&(d2-1)==0: return ((p1|p2)^d2,(n1|n2)^d2)
    return None
def parse_lrat(path):
    steps=[]
    with open(path) as f:
        for line in f:
            t=line.split()
            if not t: continue
            if t[1]=='d': continue
            i=int(t[0]); z=t.index('0',1)
            lits=[int(x) for x in t[1:z]]
            hints=[int(x) for x in t[z+1:-1]]
            steps.append((i,lits,hints))
    return steps
def lit_clause(lits):
    p=n=0
    for l in lits:
        if l>0: p|=1<<(l-1)
        else: n|=1<<(-l-1)
    return (p,n)
def convert(cls,lrat):
    """returns (used original indices in order, list of (id, h0, chain ids)), with clause store"""
    store={i+1:c for i,c in enumerate(cls)}
    derived=[]  # (id, [chain ids])  chain: first is start
    empty_id=None
    for (cid,lits,hints) in lrat:
        # assignment: negation of lemma
        tp,tn=0,0  # true-pos vars, true-neg vars (assigned false)
        lp,ln=lit_clause(lits)
        tp|=ln; tn|=lp   # lemma literal l false => var assigned so that l false
        reasons=[]  # (hid, var mask of propagated lit)
        conflict=None
        for h in hints:
            p,n=store[h]
            # literals not false: pos lit false iff var in tn; neg lit false iff var in tp
            up=p & ~tn; un=n & ~tp
            # satisfied?
            if (p & tp) or (n & tn):
                continue
            cnt=bin(up).count('1')+bin(un).count('1')
            if cnt==0: conflict=h; break
            if cnt==1:
                if up: tp|=up
                else: tn|=un
                reasons.append((h,up|un))
        if conflict is None:
            raise Exception('no conflict for %d'%cid)
        acc=store[conflict]; chain=[conflict]
        for (h,vm) in reversed(reasons):
            if (acc[0]|acc[1]) & vm:
                r=resStep(acc,store[h])
                assert r is not None
                acc=r; chain.append(h)
        assert acc[0]&~lp==0 and acc[1]&~ln==0, 'not subset'
        store[cid]=acc
        derived.append((cid,chain))
        if acc==(0,0): empty_id=cid; break
    assert empty_id is not None
    # trim
    need={empty_id}; dmap=dict(derived)
    order=[]
    for cid,chain in reversed(derived):
        if cid in need:
            order.append((cid,chain))
            for h in chain: need.add(h)
    order.reverse()
    used_orig=sorted(i for i in need if i<=len(cls))
    return used_orig, order, store
def emit(cls,nR,used_orig,order,store):
    """allocate slots, produce tokens; return dict"""
    last={}
    for idx,(cid,chain) in enumerate(order):
        for h in chain: last[h]=idx
    slot={}
    for k,i in enumerate(used_orig): slot[i]=k
    free=[]; nxt=len(used_orig); maxslot=nxt
    toks=[]; maxchain=0
    import heapq
    # frees: after step idx, free clauses with last==idx
    bylast={}
    for h,idx in last.items(): bylast.setdefault(idx,[]).append(h)
    for idx,(cid,chain) in enumerate(order):
        # dst: can reuse a slot freed at this step? (dst written after chain run) yes: clause whose last use is this step
        for h in bylast.get(idx,[]):
            heapq.heappush(free,slot[h])
        if free: s=heapq.heappop(free)
        else: s=nxt; nxt+=1
        slot[cid]=s
        toks.append(s+1); toks.append(slot[chain[0]]+1)
        for h in chain[1:]: toks.append(slot[h]+1)
        toks.append(0)
        maxchain=max(maxchain,len(chain))
    rmask=0; smask=0
    for i in used_orig:
        if i<=nR: rmask|=1<<(i-1)
        else: smask|=1<<(i-1-nR)
    return dict(toks=toks,nslots=nxt,steps=len(order),maxchain=maxchain,rmask=rmask,smask=smask)
def pycheck(cls,nR,cert,bits):
    r=[c for i,c in enumerate(cls[:nR]) if (cert['rmask']>>i)&1]+[c for i,c in enumerate(cls[nR:]) if (cert['smask']>>i)&1]
    t={i:c for i,c in enumerate(r)}
    toks=cert['toks']; pos=0
    while True:
        dst=toks[pos]-1; acc=t[toks[pos+1]-1]; pos+=2
        while toks[pos]!=0:
            acc=resStep(acc,t[toks[pos]-1]); assert acc is not None; pos+=1
        pos+=1
        if acc==(0,0): return pos==len(toks)
        t[dst]=acc
def solve(cls,nv,tag,extra_opts=(),seed=0):
    cnf='/tmp/w/r/%s.cnf'%tag; pr='/tmp/w/r/%s.lrat'%tag
    write_cnf(cnf,cls,nv)
    if os.path.exists(pr): os.remove(pr)
    r=subprocess.run([os.path.expanduser('~/.elan/toolchains/leanprover--lean4---v4.33.1/bin/cadical'),'-q','--lrat','--no-binary','--seed=%d'%seed,*extra_opts,cnf,pr],capture_output=True,text=True)
    assert r.returncode==20, (r.returncode, r.stdout[-500:], r.stderr[-500:])
    return parse_lrat(pr)
def lits_of(c):
    return [v+1 for v in bits_of(c[0])]+[-(v+1) for v in bits_of(c[1])]
def optimize(cls,nv,lemmas,tag):
    """lemmas: list of literal lists (in order). returns order [(cid,chain)], store"""
    inp='/tmp/w/r/%s.optin'%tag; out='/tmp/w/r/%s.optout'%tag
    with open(inp,'w') as f:
        f.write('%d %d %d\n'%(nv,len(cls),len(lemmas)))
        for c in cls: f.write(' '.join(map(str,lits_of(c)))+' 0\n')
        for l in lemmas: f.write(' '.join(map(str,l))+' 0\n')
    subprocess.run(['/tmp/w/r/opt',inp,out],check=True,capture_output=True)
    store={i+1:c for i,c in enumerate(cls)}
    derived=[]; N=len(cls); empty=None
    with open(out) as f:
        for k,line in enumerate(f):
            t=line.split()
            if t[0]=='X': continue
            z=t.index('0'); chain=[int(x) for x in t[:z]]; lits=[int(x) for x in t[z+1:-1]]
            cid=N+k+1
            acc=store[chain[0]]
            for h in chain[1:]:
                acc=resStep(acc,store[h]); assert acc is not None
            assert acc==lit_clause(lits)
            store[cid]=acc; derived.append((cid,chain))
            if acc==(0,0): empty=cid; break
    assert empty is not None
    need={empty}; order=[]
    for cid,chain in reversed(derived):
        if cid in need:
            order.append((cid,chain)); need.update(chain)
    order.reverse()
    used_orig=sorted(i for i in need if i<=N)
    os.remove(inp); os.remove(out)
    return used_orig,order,store
def optimize2(cls,nv,order,store,tag,rounds=4):
    """absorb single-use lemmas. order: [(cid,chain)] trimmed. returns used_orig, order, store"""
    N=len(cls)
    best=None
    for rnd in range(rounds):
        ids=[cid for cid,_ in order]; pos={cid:k+1 for k,cid in enumerate(ids)}
        use={}; usr={}
        for cid,chain in order:
            for h in chain:
                if h>N: use[h]=use.get(h,0)+1; usr[h]=cid
        users=[(pos[usr[cid]] if use.get(cid,0)==1 else 0) for cid in ids]
        lemmas=[lits_of(store[cid]) for cid in ids]
        inp='/tmp/w/r/%s.optin'%tag; out='/tmp/w/r/%s.optout'%tag; uf='/tmp/w/r/%s.users'%tag
        with open(inp,'w') as f:
            f.write('%d %d %d\n'%(nv,N,len(lemmas)))
            for c in cls: f.write(' '.join(map(str,lits_of(c)))+' 0\n')
            for l in lemmas: f.write(' '.join(map(str,l))+' 0\n')
        open(uf,'w').write(' '.join(map(str,users))+'\n')
        subprocess.run(['/tmp/w/r/opt2',inp,out,uf],check=True,capture_output=True)
        st={i+1:c for i,c in enumerate(cls)}; derived=[]; empty=None
        with open(out) as f:
            for k,line in enumerate(f):
                t=line.split()
                if t[0] in ('X','S'): continue
                z=t.index('0'); chain=[int(x) for x in t[:z]]
                cid=N+k+1
                acc=st[chain[0]]
                for h in chain[1:]:
                    acc=resStep(acc,st[h]); assert acc is not None
                st[cid]=acc; derived.append((cid,chain))
                if acc==(0,0): empty=cid; break
        for e in (inp,out,uf): os.remove(e)
        assert empty is not None
        need={empty}; no=[]
        for cid,chain in reversed(derived):
            if cid in need: no.append((cid,chain)); need.update(chain)
        no.reverse()
        cost=sum(len(ch)+2 for _,ch in no)
        if best is not None and cost>=best[0]: break
        best=(cost,sorted(i for i in need if i<=N),no,st)
        order,store=no,st
    return best[1],best[2],best[3]
