import re,sys,os
sys.path.insert(0,"/tmp/w314")
from consts import consts
TEMPLATE="/home/user/open-math-agents/proofs/Green14.W_3_14.R1.H3.R1.H1.lean"
def instance(cert, board, r1, r2, extras, ns):
    src=open(TEMPLATE).read()
    head=src[src.index("namespace OMA.W314H3"):src.index("set_option maxHeartbeats 0 in")]
    rails,kernel,decode,P=consts(board)
    def sub(name,val):
        nonlocal head
        head,n=re.subn(r"(private def %s : Nat := )0x[0-9a-f]+"%name, lambda m:m.group(1)+hex(val), head); assert n==1,name
    sub("rails",rails); sub("kernel",kernel); sub("decode",decode)
    sub("blankMask",sum(1<<(9*p) for p in range(board) if p<=r1 or p>=r2))
    def rep(a,b):
        nonlocal head
        assert head.count(a)==1,(a,head.count(a)); head=head.replace(a,b)
    init="choose (choose ⟨blankMask, 0,0,0,0,0⟩ %d) %d"%(r1,r2)
    comp="choose_compatible (choose_compatible blank red h86) red h98"
    hyps=""; args=""
    for k,(col,x) in enumerate(extras):
        if col=="r":
            init="choose (%s) %d"%(init,x); comp="choose_compatible (%s) red ⟨by decide, hE%d⟩"%(comp,k)
            hyps+=" (hE%d : c %d = true)"%(k,x)
        else:
            init="erase (%s) %d"%(init,x); comp="erase_compatible (%s) (fun h => Bool.false_ne_true (hE%d.symm.trans h.2))"%(comp,k)
            hyps+=" (hE%d : c %d = false)"%(k,x)
        args+=" hE%d"%k
    rep("namespace OMA.W314H3","namespace "+ns)
    rep("private def board : Nat := 182","private def board : Nat := %d"%board)
    rep("(x % 2579)","(x %% %d)"%P)
    rep("private def initial : State := choose (choose ⟨blankMask, 0,0,0,0,0⟩ 86) 98","private def initial : State := "+init)
    rep("(if b then 2 else 13)*d < 182 ∧","(if b then 2 else 13)*d < %d ∧"%board)
    rep("(hAnchor : c 86 = true) (hRed : c 98 = true)","(hAnchor : c %d = true) (hRed : c %d = true)"%(r1,r2))
    rep("(hBlue : ∀ p : Nat, 86 < p → p < 98 → c p = false) : Forces c","(hBlue : ∀ p : Nat, %d < p → p < %d → c p = false)%s : Forces c"%(r1,r2,hyps))
    rep("have out : q ≤ 86 ∨ 98 ≤ q","have out : q ≤ %d ∨ %d ≤ q"%(r1,r2))
    rep("t.val ≤ 86 ∨ 98 ≤ t.val →","t.val ≤ %d ∨ %d ≤ t.val →"%(r1,r2))
    rep("have h86 : HasRed c 86 := ⟨by decide, hAnchor⟩","have h86 : HasRed c %d := ⟨by decide, hAnchor⟩"%r1)
    rep("have h98 : HasRed c 98 := ⟨by decide, hRed⟩","have h98 : HasRed c %d := ⟨by decide, hRed⟩"%r2)
    rep("    (choose_compatible (choose_compatible blank red h86) red h98)","    ("+comp+")")
    body=[head.rstrip()+"\n"]
    gates=[];tops=[];L=None
    for line in open(cert):
        f=line.split()
        if f[0]=="G":
            bs=[int(x) for x in f[5:]]
            words=[]
            for i in range(0,len(bs),128):
                w=0
                for j,b in enumerate(bs[i:i+128]): w|=b<<(8*j)
                words.append(hex(w))
            k=len(gates)
            body.append("set_option maxHeartbeats 0 in\nset_option maxRecDepth 12000 in\nprivate def g%d : Gate :=\n  gateOfSlice %s %s 0x%s 0x%s #[%s] %d (by decide +kernel)\n"%(k,f[1],f[2],f[3],f[4],", ".join(words),len(bs)))
            gates.append("g%d"%k)
        elif f[0]=="T": tops.append("(%s,%s)"%(f[1],f[2]))
        else: L=int(f[1])
    body.append("private def gates : List Gate := [%s]\n"%", ".join(gates))
    body.append("private def topInstructions : List (Nat × Nat) := [%s]\n"%", ".join(tops))
    body.append("private def top := actions (sparseWord topInstructions) %d\n"%L)
    body.append("set_option maxHeartbeats 0 in\nset_option maxRecDepth 12000 in\nprivate theorem certified : verifyWith top gates initial 64 0 ≠ 0 := by decide +kernel\n")
    body.append("""theorem sliced (c : Nat → Bool)
    (anchor : c %d = true) (red : c %d = true)
    (blue : ∀ p : Nat, %d < p → p < %d → c p = false)%s : Forces c :=
  force98 (verifyWith_sound top gates (actions_sound (sparseWord topInstructions) %d)
    64 initial 0 certified) c anchor red blue%s

end %s
"""%(r1,r2,r1,r2,hyps,L,args,ns))
    return "\n".join(body)
def gen(board,r1,r2,extras,heur=6,smax=2500):
    name="/tmp/w314/c_%d_%d_%d_%s.cert"%(board,r1,r2,"".join(c+str(x) for c,x in extras))
    os.system("/tmp/w314/g2 %d %d %d %d 64 %d %s > %s"%(board,heur,r1,r2,smax," ".join(c+str(x) for c,x in extras),name))
    return name
def build(out, imp, insts, final):
    txt="import "+imp+"\n\n/-! Kernel-reducible search certificates for mixed arithmetic progressions.\nVerifier adapted from the merged proof of Green14.W_3_14.R1.H3.R1.H1 (Genbox). -/\n\n"
    for (board,r1,r2,extras,ns) in insts:
        txt+=instance(gen(board,r1,r2,extras),board,r1,r2,extras,ns)+"\n"
    txt+=final
    open(out,"w").write(txt); print(out,os.path.getsize(out))
if __name__=="__main__":
    exec(sys.argv[1])
