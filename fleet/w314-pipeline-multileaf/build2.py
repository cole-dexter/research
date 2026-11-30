import re,sys,os,subprocess
sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
from consts import consts
TEMPLATE="/home/user/open-math-agents/proofs/Green14.W_3_14.R1.H3.R1.H1.lean"
def build(out, board, r1, r2, imp, ns, target, leaves, heur=12, gf=64, smax=800):
    """leaves: list of preset lists like ['b86','r74'] (applied in order after the two reds)."""
    src=open(TEMPLATE).read()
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
    rep("private def initial : State := choose (choose ⟨blankMask, 0,0,0,0,0⟩ 86) 98","private def base : State := choose (choose ⟨blankMask, 0,0,0,0,0⟩ %d) %d"%(r1,r2))
    rep("(if b then 2 else 13)*d < 182 ∧","(if b then 2 else 13)*d < %d ∧"%board)
    rep("theorem force98 (cert : Closed initial) (c : Nat → Bool)","theorem force98 (s : State) (cert : Closed s) (c : Nat → Bool)")
    rep("(hAnchor : c 86 = true) (hRed : c 98 = true)","(hAnchor : c %d = true) (hRed : c %d = true)"%(r1,r2))
    rep("(hBlue : ∀ p : Nat, 86 < p → p < 98 → c p = false) : Forces c := by","(hBlue : ∀ p : Nat, %d < p → p < %d → c p = false)\n    (step : NoRedTriples c → Compatible base c → Compatible s c) : Forces c := by"%(r1,r2))
    rep("have out : q ≤ 86 ∨ 98 ≤ q","have out : q ≤ %d ∨ %d ≤ q"%(r1,r2))
    rep("t.val ≤ 86 ∨ 98 ≤ t.val →","t.val ≤ %d ∨ %d ≤ t.val →"%(r1,r2))
    rep("have h86 : HasRed c 86 := ⟨by decide, hAnchor⟩","have h86 : HasRed c %d := ⟨by decide, hAnchor⟩"%r1)
    rep("have h98 : HasRed c 98 := ⟨by decide, hRed⟩","have h98 : HasRed c %d := ⟨by decide, hRed⟩"%r2)
    rep("  exact cert c red blue\n    (choose_compatible (choose_compatible blank red h86) red h98)","  exact cert c red blue\n    (step red (choose_compatible (choose_compatible blank red h86) red h98))")
    body=[head.rstrip()+"\n"]
    body.append("private lemma notRed {c : Nat → Bool} {p : Nat} (h : c p = false) : ¬ HasRed c p :=\n  fun hr => Bool.false_ne_true (h.symm.trans hr.2)\n")
    here=os.path.dirname(os.path.abspath(__file__)); total=0; final=[]
    for j,pre in enumerate(leaves):
        r=subprocess.run([here+"/g2",str(board),str(heur),str(r1),str(r2),str(gf),str(smax)]+pre,capture_output=True,text=True)
        assert r.returncode==0,r.stderr
        print(pre,r.stderr.strip())
        gates=[];tops=[];L=None
        for line in r.stdout.splitlines():
            f=line.split()
            if f[0]=="G":
                bs=[int(x) for x in f[5:]]
                words=[]
                for i in range(0,len(bs),128):
                    w=0
                    for k2,b in enumerate(bs[i:i+128]): w|=b<<(8*k2)
                    words.append(hex(w))
                k=len(gates)
                body.append("set_option maxHeartbeats 0 in\nset_option maxRecDepth 12000 in\nprivate def g%d_%d : Gate :=\n  gateOfSlice %s %s 0x%s 0x%s #[%s] %d (by decide +kernel)\n"%(j,k,f[1],f[2],f[3],f[4],", ".join(words),len(bs)))
                gates.append("g%d_%d"%(j,k))
            elif f[0]=="T": tops.append("(%s,%s)"%(f[1],f[2]))
            else: L=int(f[1])
        total+=L
        st="base"; comp="hc"; hyps=[]
        for i,x in enumerate(pre):
            pt=int(x[1:])
            if x[0]=="r":
                st="choose (%s) %d"%(st,pt) if st!="base" else "choose base %d"%pt
                comp="choose_compatible (%s) nr ⟨by decide, h%d⟩"%(comp,i)
                hyps.append("(h%d : c %d = true)"%(i,pt))
            else:
                st="erase (%s) %d"%(st,pt) if st!="base" else "erase base %d"%pt
                comp="erase_compatible (%s) (notRed h%d)"%(comp,i)
                hyps.append("(h%d : c %d = false)"%(i,pt))
        body.append("private def gates%d : List Gate := [%s]\n"%(j,", ".join(gates)))
        body.append("private def topInstructions%d : List (Nat × Nat) := [%s]\n"%(j,", ".join(tops)))
        body.append("private def top%d := actions (sparseWord topInstructions%d) %d\n"%(j,j,L))
        body.append("private def init%d : State := %s\n"%(j,st))
        body.append("set_option maxHeartbeats 0 in\nset_option maxRecDepth 12000 in\nprivate theorem certified%d : verifyWith top%d gates%d init%d 64 0 ≠ 0 := by decide +kernel\n"%(j,j,j,j))
        body.append("""theorem leaf%d (c : Nat → Bool)
    (anchor : c %d = true) (red : c %d = true)
    (blue : ∀ p : Nat, %d < p → p < %d → c p = false)
    %s : Forces c :=
  force98 init%d (verifyWith_sound top%d gates%d (actions_sound (sparseWord topInstructions%d) %d)
    64 init%d 0 certified%d) c anchor red blue
    (fun nr hc => %s)
"""%(j,r1,r2,r1,r2," ".join(hyps),j,j,j,j,L,j,j,comp))
        names=["h%d"%i for i in range(len(pre))]
        pat=names[0] if len(names)==1 else "⟨"+", ".join(names)+"⟩"
        final.append((pat,"exact %s.leaf%d c anchor red blue %s"%(ns,j," ".join(names))))
    body.append("end %s\n"%ns)
    t="theorem OMA.solution : %s := by\n  intro c anchor red group blue\n"%target
    if len(final)==1:
        t+="  obtain %s := group\n  %s\n"%final[0]
    else:
        t+="  rcases group with "+" | ".join(p for p,_ in final)+"\n"+"".join("  · %s\n"%e for _,e in final)
    body.append(t)
    open(out,"w").write("\n".join(body))
    print(out,os.path.getsize(out),"total branch points",total)
if __name__=="__main__":
    exec(sys.argv[1])
