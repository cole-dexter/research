import re,sys
import os; sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
from consts import consts
def build(cert, out, board, r1, r2, imp, ns, target, intro, presets=(), gf=64):
    src=open("/home/user/open-math-agents/proofs/Green14.W_3_14.R1.H3.R1.H1.lean").read()
    head=src[:src.index("set_option maxHeartbeats 0 in")]
    rails,kernel,decode,P=consts(board)
    def sub(name,val):
        nonlocal head
        head,n=re.subn(r"(private def %s : Nat := )0x[0-9a-f]+"%name, lambda m:m.group(1)+hex(val), head); assert n==1,name
    sub("rails",rails); sub("kernel",kernel); sub("decode",decode)
    sub("blankMask",sum(1<<(9*p) for p in range(board) if p<=r1 or p>=r2))
    def rep(a,b,cnt=1):
        nonlocal head
        assert head.count(a)==cnt,(a,head.count(a)); head=head.replace(a,b)
    rep("import OMAReductions.R_Green14_W_3_14_R1_H3_R1","import "+imp)
    rep("namespace OMA.W314H3","namespace "+ns)
    rep("private def board : Nat := 182","private def board : Nat := %d"%board)
    rep("(x % 2579)","(x %% %d)"%P)
    init="choose (choose ⟨blankMask, 0,0,0,0,0⟩ %d) %d"%(r1,r2)
    compat="(choose_compatible (choose_compatible blank red h86) red h98)"
    hyps=""; args=""; shyps=""
    for i,(x,isred) in enumerate(presets):
        if isred:
            init="choose (%s) %d"%(init,x)
            compat="(choose_compatible %s red ⟨by decide, hPre%d⟩)"%(compat,i)
        else:
            init="erase (%s) %d"%(init,x)
            compat="(erase_compatible %s (fun h => Bool.false_ne_true (hPre%d.symm.trans h.2)))"%(compat,i)
        hyps+=" (hPre%d : c %d = %s)"%(i,x,"true" if isred else "false")
        shyps+=" (pre%d : c %d = %s)"%(i,x,"true" if isred else "false")
        args+=" pre%d"%i
    rep("private def initial : State := choose (choose ⟨blankMask, 0,0,0,0,0⟩ 86) 98","private def initial : State := "+init)
    rep("    (choose_compatible (choose_compatible blank red h86) red h98)","    "+compat)
    rep("(if b then 2 else 13)*d < 182 ∧","(if b then 2 else 13)*d < %d ∧"%board)
    rep("(hAnchor : c 86 = true) (hRed : c 98 = true)","(hAnchor : c %d = true) (hRed : c %d = true)%s"%(r1,r2,hyps))
    rep("(hBlue : ∀ p : Nat, 86 < p → p < 98 → c p = false)","(hBlue : ∀ p : Nat, %d < p → p < %d → c p = false)"%(r1,r2))
    rep("have out : q ≤ 86 ∨ 98 ≤ q","have out : q ≤ %d ∨ %d ≤ q"%(r1,r2))
    rep("t.val ≤ 86 ∨ 98 ≤ t.val →","t.val ≤ %d ∨ %d ≤ t.val →"%(r1,r2))
    rep("have h86 : HasRed c 86 := ⟨by decide, hAnchor⟩","have h86 : HasRed c %d := ⟨by decide, hAnchor⟩"%r1)
    rep("have h98 : HasRed c 98 := ⟨by decide, hRed⟩","have h98 : HasRed c %d := ⟨by decide, hRed⟩"%r2)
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
    (anchor : c %d = true) (red : c %d = true)%s
    (blue : ∀ p : Nat, %d < p → p < %d → c p = false) : Forces c :=
  force98 (verifyWith_sound top gates (actions_sound (sparseWord topInstructions) %d)
    64 initial 0 certified) c anchor red%s blue

end %s

theorem OMA.solution : %s := by
%s"""%(r1,r2,shyps,r1,r2,L,args,ns,target,intro))
    open(out,"w").write("\n".join(body))
    import os; print(out,os.path.getsize(out),"gates",len(gates),"tops",len(tops))
if __name__=="__main__":
    exec(sys.argv[1])
