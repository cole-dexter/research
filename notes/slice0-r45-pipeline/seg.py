import sys,pickle,re,heapq
sys.path.insert(0,'/tmp/w/r')
from mk import *
SEGLEAN = r'''
def eqCl : List (Nat × Nat) → List (Nat × Nat) → Bool
  | [], [] => true
  | (p1, n1) :: r1, (p2, n2) :: r2 =>
    match Nat.beq p1 p2 with
    | false => false
    | true =>
      match Nat.beq n1 n2 with
      | false => false
      | true => eqCl r1 r2
  | _, _ => false
theorem eqCl_sound : ∀ (l1 l2 : List (Nat × Nat)), eqCl l1 l2 = true → l1 = l2
  | [], [], _ => rfl
  | [], _ :: _, h => by simp [eqCl] at h
  | _ :: _, [], h => by simp [eqCl] at h
  | (p1, n1) :: r1, (p2, n2) :: r2, h => by
    unfold eqCl at h
    cases hp : Nat.beq p1 p2 with
    | false => rw [hp] at h; cases h
    | true =>
      rw [hp] at h
      dsimp only at h
      cases hn : Nat.beq n1 n2 with
      | false => rw [hn] at h; cases h
      | true =>
        rw [hn] at h
        dsimp only at h
        have e1 : p1 = p2 := Nat.eq_of_beq_eq_true hp
        have e2 : n1 = n2 := Nat.eq_of_beq_eq_true hn
        rw [e1, e2, eqCl_sound r1 r2 h]
def runSeg (bits mask perChunkM1 : Nat) (t : BTree (Nat × Nat)) (st : BitStream)
    (steps : Nat) (chainFuel : Nat) : Option (BTree (Nat × Nat)) :=
  match steps with
  | 0 => some t
  | s + 1 =>
    match st.next bits mask perChunkM1 with
    | none => none
    | some (dstTok, st1) =>
      match dstTok with
      | 0 => none
      | dst + 1 =>
        match st1.next bits mask perChunkM1 with
        | none => none
        | some (firstTok, st2) =>
          match firstTok with
          | 0 => none
          | h0 + 1 =>
            match runChain bits mask perChunkM1 t st2 (t.get h0) chainFuel with
            | none => none
            | some (cl, st3) => runSeg bits mask perChunkM1 (t.set dst cl) st3 s chainFuel
theorem runSeg_sound {a : Nat → Bool} {bits mask perChunkM1 : Nat} :
    ∀ steps t st cf t', t.All (validCl a) →
      runSeg bits mask perChunkM1 t st steps cf = some t' → t'.All (validCl a)
  | 0, t, _, _, t', ht, h => by
    simp only [runSeg, Option.some.injEq] at h
    exact h ▸ ht
  | s + 1, t, st, cf, t', ht, h => by
    unfold runSeg at h
    cases h1 : st.next bits mask perChunkM1 with
    | none => rw [h1] at h; cases h
    | some p1 =>
      rcases p1 with ⟨dstTok, st1⟩
      rw [h1] at h
      cases dstTok with
      | zero => cases h
      | succ dst =>
        dsimp only at h
        cases h2 : st1.next bits mask perChunkM1 with
        | none => rw [h2] at h; cases h
        | some p2 =>
          rcases p2 with ⟨firstTok, st2⟩
          rw [h2] at h
          cases firstTok with
          | zero => cases h
          | succ h0 =>
            dsimp only at h
            cases h3 : runChain bits mask perChunkM1 t st2 (t.get h0) cf with
            | none => rw [h3] at h; cases h
            | some p3 =>
              rcases p3 with ⟨cl, st3⟩
              rw [h3] at h
              dsimp only at h
              have hcl : validCl a cl :=
                runChain_sound ht cf st2 (t.get h0) cl st3 (t.get_all ht h0) h3
              exact runSeg_sound s _ st3 cf t' (t.set_all ht dst cl hcl) h
def checkSeg (depth tokBits tokMask perChunkM1 steps chainFuel fMask : Nat)
    (F Lin Lout : List (Nat × Nat)) (outSlots : List Nat) (chunks : List Nat) : Bool :=
  match loadTree depth (filterMask fMask F ++ Lin) with
  | none => false
  | some t =>
    match runSeg tokBits tokMask perChunkM1 t (.mk 0 0 chunks) steps chainFuel with
    | none => false
    | some t' => eqCl (outSlots.map t'.get) Lout
theorem seg_sound (depth tokBits tokMask perChunkM1 steps chainFuel fMask : Nat)
    (F Lin Lout : List (Nat × Nat)) (outSlots : List Nat) (chunks : List Nat)
    (h : checkSeg depth tokBits tokMask perChunkM1 steps chainFuel fMask F Lin Lout outSlots chunks = true)
    (a : Nat → Bool)
    (hF : ∀ cl ∈ F, cl.1 &&& cl.2 = 0 ∧ ∃ v, (cl.1.testBit v = true ∧ a v = true) ∨ (cl.2.testBit v = true ∧ a v = false))
    (hL : ∀ cl ∈ Lin, cl.1 &&& cl.2 = 0 ∧ ∃ v, (cl.1.testBit v = true ∧ a v = true) ∨ (cl.2.testBit v = true ∧ a v = false)) :
    ∀ cl ∈ Lout, cl.1 &&& cl.2 = 0 ∧ ∃ v, (cl.1.testBit v = true ∧ a v = true) ∨ (cl.2.testBit v = true ∧ a v = false) := by
  unfold checkSeg at h
  have hAll : ∀ cl ∈ filterMask fMask F ++ Lin, validCl a cl := by
    intro cl hcl
    rw [List.mem_append] at hcl
    rcases hcl with h' | h'
    · exact hF cl (mem_filterMask h')
    · exact hL cl h'
  cases hload : loadTree depth (filterMask fMask F ++ Lin) with
  | none => rw [hload] at h; cases h
  | some t =>
    rw [hload] at h
    dsimp only at h
    cases hrun : runSeg tokBits tokMask perChunkM1 t (.mk 0 0 chunks) steps chainFuel with
    | none => rw [hrun] at h; cases h
    | some t' =>
      rw [hrun] at h
      dsimp only at h
      have ht' := runSeg_sound steps t _ chainFuel t' (loadTree_all hAll hload) hrun
      have heq := eqCl_sound _ _ h
      intro cl hcl
      rw [← heq] at hcl
      rcases List.mem_map.mp hcl with ⟨s, _, rfl⟩
      exact t'.get_all ht' s
'''
VTXT='cl.1 &&& cl.2 = 0 ∧ ∃ v, (cl.1.testBit v = true ∧ a v = true) ∨ (cl.2.testBit v = true ∧ a v = false)'
def segment(cls,nR,order,store,cuts):
    """returns list of segment dicts. cuts: step indices (sorted), final segment after last cut."""
    N=len(cls)
    last={}
    for idx,(cid,chain) in enumerate(order):
        for h in chain: last[h]=idx
    born={cid:idx for idx,(cid,_) in enumerate(order)}
    bounds=[0]+list(cuts)+[len(order)]
    Ls=[[]]
    for b in cuts:
        Ls.append(sorted(cid for cid,i in born.items() if i<b and last.get(cid,-1)>=b))
    segs=[]
    for j in range(len(bounds)-1):
        lo,hi=bounds[j],bounds[j+1]; final=(j==len(bounds)-2)
        Lin=Ls[j]; Lout=[] if final else Ls[j+1]; outset=set(Lout)
        usedo=sorted({h for cid,ch in order[lo:hi] for h in ch if h<=N})
        slot={}
        for k,i in enumerate(usedo): slot[i]=k
        for k,i in enumerate(Lin): slot[i]=len(usedo)+k
        nxt=len(usedo)+len(Lin); free=[]
        # free input lemmas never used in this segment and not outputs: just leave
        bylast={}
        for h in list(slot):
            pass
        toks=[]; maxchain=0
        for idx in range(lo,hi):
            cid,chain=order[idx]
            for h in set(chain):
                if last[h]==idx and h not in outset: heapq.heappush(free,slot[h])
            if free: s=heapq.heappop(free)
            else: s=nxt; nxt+=1
            slot[cid]=s
            toks.append(s+1); toks.append(slot[chain[0]]+1)
            for h in chain[1:]: toks.append(slot[h]+1)
            toks.append(0); maxchain=max(maxchain,len(chain))
        fmask=0
        for i in usedo: fmask|=1<<(i-1)
        segs.append(dict(toks=toks,nslots=nxt,steps=hi-lo,maxchain=maxchain,fmask=fmask,Lin=[store[i] for i in Lin],Lout=[store[i] for i in Lout],outSlots=[slot[i] for i in Lout],final=final))
    return segs
def pyseg(cls,seg):
    t={}
    k=0
    for i,c in enumerate(cls):
        if (seg['fmask']>>i)&1: t[k]=c; k+=1
    for c in seg['Lin']: t[k]=c; k+=1
    toks=seg['toks']; pos=0; n=0
    while pos<len(toks):
        dst=toks[pos]-1; acc=t[toks[pos+1]-1]; pos+=2
        while toks[pos]!=0:
            acc=resStep(acc,t[toks[pos]-1]); assert acc is not None; pos+=1
        pos+=1; n+=1
        if seg['final'] and acc==(0,0): return pos==len(toks)
        t[dst]=acc
    return (not seg['final']) and n==seg['steps'] and [t[s] for s in seg['outSlots']]==seg['Lout']
def chunk_text(tag,toks,bits,per_chunk=256,private=True):
    chunks=[]
    for i in range(0,len(toks),per_chunk):
        w=0
        for k,t in enumerate(toks[i:i+per_chunk]): w|=t<<(bits*k)
        chunks.append('0x%x'%w)
    out=[]; names=[]; GROUP=40
    for gi in range(0,len(chunks),GROUP):
        nm='chunks_%s_%d'%(tag,gi//GROUP); names.append(nm)
        out.append('private def %s : List Nat := [\n%s\n]'%(nm,',\n'.join(chunks[gi:gi+GROUP])))
    out.append('private def chunks_%s : List Nat := List.flatten [%s]'%(tag,','.join(names)))
    return '\n'.join(out)
def cl_list_text(L):
    return '[\n'+',\n'.join('(0x%x,0x%x)'%c for c in L)+'\n]'
def seg_list_defs(j,L,per=400):
    parts=[]; names=[]
    for i in range(0,max(len(L),1),per):
        nm='seg%d_%d'%(j,i//per); names.append(nm)
        parts.append('private def %s : List (Nat × Nat) := %s'%(nm,cl_list_text(L[i:i+per])))
    parts.append('private def seg%d : List (Nat × Nat) := %s'%(j,' ++ '.join(names)))
    return '\n'.join(parts)
def seg_params(seg,per_chunk=256):
    ns=seg['nslots']; bits=max(1,ns.bit_length()); tdepth=max(1,(ns-1).bit_length())
    extra=1 if seg['final'] else 0
    return bits,'%d %d %d %d %d %d'%(tdepth,bits,(1<<bits)-1,per_chunk-1,seg['steps']+extra,seg['maxchain']+2)
def step_file(redid,k,seg):
    """proof file text for hypothesis k of reduction redid"""
    lines=open(SIB,encoding='utf-8').read().split('\n')
    core='\n'.join(lines[2:412])   # namespace .. runSteps_sound
    mod='OMAReductions.R_'+re.sub(r'[^A-Za-z0-9]','_',redid)
    bits,params=seg_params(seg)
    body=chunk_text('g0',seg['toks'],bits)
    outs='['+','.join(map(str,seg['outSlots']))+']'
    chk='set_option maxRecDepth 2000000 in\n'
    if k==1:
        fin='''theorem OMA.solution : OMA.R_%s.H1 := by
  intro a hF
  refine OMA.R45.seg_sound %s 0x%x _ [] _ %s OMA.R45.chunks_g0 ?_ a hF (fun _ h => absurd h List.not_mem_nil)
  decide +kernel
'''%(mod.split('R_',1)[1],params,seg['fmask'],outs)
    else:
        fin='''theorem OMA.solution : OMA.R_%s.H%d := by
  intro a hF hL
  refine OMA.R45.seg_sound %s 0x%x _ _ _ %s OMA.R45.chunks_g0 ?_ a hF hL
  decide +kernel
'''%(mod.split('R_',1)[1],k,params,seg['fmask'],outs)
    return 'import %s\nimport Mathlib\n\n%s\n%s\n%s\n\nend OMA.R45\n\nset_option maxRecDepth 2000000 in\n%s'%(mod,core,SEGLEAN,body,fin)
def privatize(txt):
    out=[]
    for ln in txt.split('\n'):
        if re.match(r'(def|inductive|abbrev|structure|instance)\s',ln): ln='private '+ln
        out.append(ln)
    return '\n'.join(out)
def reduction_file(pid,rn,n,mask,gname,a,segs,form):
    """reduction text for target step pid (H k of its reduction), segments segs (last is final)"""
    depth=a[3]
    aL,aG,specs,R,S,nv=build(n,mask,gname,depth)
    lines=open(SIB,encoding='utf-8').read().split('\n')
    fwtxt='\n'.join(lines[4:1115])   # after 'namespace OMA.R45' line .. refute_of_checkInstance
    if gname=='B': fwtxt=fwtxt.replace('0xcb94e332f53ae143a3b6933356490b','0xacb96354eb266b51b2b6553699403b')
    fwtxt=privatize(fwtxt)
    m=re.match(r'(.*\.R\d+)\.H(\d+)$',pid); pred,pk=m.group(1),m.group(2)
    pmod='OMAReductions.R_'+re.sub(r'[^A-Za-z0-9]','_',pred)
    ns='OMA.R_'+re.sub(r'[^A-Za-z0-9]','_',pid)+'_R%d'%rn
    fin=segs[-1]; bits,params=seg_params(fin)
    nh=len(segs)-1
    out=['import %s\nimport Mathlib\n'%pmod]
    out.append('/-! Splits one gluing instance of the R(4,5) proof into consecutive segments of a single resolution\nrefutation. The clause list `baseF` is the CNF of the instance (Ramsey clauses and lex-leader symmetry clauses);\neach hypothesis states that an explicit list of clauses follows from the previous ones; the last segment,\nwhich derives the empty clause, is replayed in this file. -/\n')
    out.append('namespace %s\n'%ns)
    out.append(fwtxt)
    out.append('private def autsL_g0 : List (List Nat) := [\n%s\n]'%(',\n'.join('['+','.join(map(str,p))+']' for p in aL)))
    out.append('private def autsG_g0 : List (List Nat) := [\n%s\n]'%(',\n'.join('['+','.join(map(str,p))+']' for p in aG)))
    out.append('private def specs_g0 : List (Nat × Nat × Nat) := [\n%s\n]'%(hexlist(['(%d,%d,%d)'%s for s in specs],16)))
    out.append('private def baseF : List (Nat × Nat) :=\n  ramseyClauses %d %d ++ symClausesAux %d autsL_g0 autsG_g0 specs_g0 (%d * 16)'%(n,mask,n,n))
    for j in range(1,nh+1):
        out.append(seg_list_defs(j,segs[j-1]['Lout']))
    out.append(chunk_text('g0',fin['toks'],bits))
    out.append('private lemma autL_ok_g0 : autsL_g0.all (checkAuto %d %d) = true := by decide +kernel'%(n,mask))
    out.append('private lemma autG_ok_g0 : autsG_g0.all (checkAuto 16 g16Mask) = true := by decide +kernel')
    out.append('private lemma spec_ok_g0 : specs_g0.all (fun sp => decide (sp.1 < autsL_g0.length) && decide (sp.2.1 < autsG_g0.length)) = true := by decide +kernel')
    out.append('''private def checkFinal (depth tokBits tokMask perChunkM1 steps chainFuel fMask : Nat) (chunks : List Nat) : Bool :=
  match loadTree depth (filterMask fMask baseF ++ seg%d) with
  | none => false
  | some t => runSteps tokBits tokMask perChunkM1 t (.mk 0 0 chunks) steps chainFuel
set_option maxRecDepth 2000000 in
private lemma chk_final : checkFinal %s 0x%x chunks_g0 = true := by
  decide +kernel
private lemma glue_all (hS : ∀ a : Nat → Bool, (∀ cl ∈ baseF, validCl a cl) → ∀ cl ∈ seg%d, validCl a cl)
    (rows : Fin %d → Fin 16 → Bool) : HasClique %d %d rows := by
  obtain ⟨rows', hlift, hLex⟩ := exists_lexmax_orbit %d %d rows
  apply hlift
  by_contra hNo
  let a0 : Nat → Bool := fun v =>
    if h : v < %d * 16 then rows' ⟨v / 16, by omega⟩ ⟨v %% 16, by omega⟩ else false
  have ha0 : ∀ (i : Fin %d) (j : Fin 16), a0 (i.val * 16 + j.val) = rows' i j := by
    intro i j
    have hlt : i.val * 16 + j.val < %d * 16 := by have := i.isLt; have := j.isLt; omega
    simp only [a0, hlt, ↓reduceDIte]
    have hdiv : (i.val * 16 + j.val) / 16 = i.val := by have := j.isLt; omega
    have hmod : (i.val * 16 + j.val) %% 16 = j.val := by have := j.isLt; omega
    congr 1 <;> exact Fin.ext (by assumption)
  have hSpec' : ∀ sp ∈ specs_g0, sp.1 < autsL_g0.length ∧ sp.2.1 < autsG_g0.length := by
    intro sp hsp
    have h1 := List.all_eq_true.mp spec_ok_g0 sp hsp
    rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at h1
    exact h1
  obtain ⟨aExt, hAgree, hSym⟩ := symClausesAux_sound hLex autL_ok_g0 autG_ok_g0 specs_g0 (%d * 16) a0 le_rfl ha0 hSpec'
  have hRam := ramseyClauses_sound ha0 hNo
  have hF : ∀ cl ∈ baseF, validCl aExt cl := by
    intro cl hcl
    unfold baseF at hcl
    rw [List.mem_append] at hcl
    rcases hcl with h1 | h2
    · exact validCl_agree (hRam cl h1).1 (hRam cl h1).2 hAgree
    · exact hSym cl h2
  have hL := hS aExt hF
  have hAll : ∀ cl ∈ filterMask 0x%x baseF ++ seg%d, validCl aExt cl := by
    intro cl hcl
    rw [List.mem_append] at hcl
    rcases hcl with h1 | h2
    · exact hF cl (mem_filterMask h1)
    · exact hL cl h2
  have hc := chk_final
  unfold checkFinal at hc
  cases hload : loadTree %s (filterMask 0x%x baseF ++ seg%d) with
  | none => rw [hload] at hc; cases hc
  | some t =>
    rw [hload] at hc
    exact runSteps_sound _ t _ _ (loadTree_all hAll hload) hc
'''%(nh,params,fin['fmask'],nh,n,n,mask,n,mask,n,n,n,n,fin['fmask'],nh,params.split()[0],fin['fmask'],nh))
    for j in range(1,nh+1):
        prem=''.join('    (∀ cl ∈ seg%d, %s) →\n'%(j-1,VTXT) for _ in ([0] if j>1 else []))
        out.append('/-- Segment %d: the clauses of `seg%d` are consequences of the instance CNF%s. -/\ndef H%d : Prop :=\n  ∀ a : Nat → Bool,\n    (∀ cl ∈ baseF, %s) →\n%s    ∀ cl ∈ seg%d, %s'%(j,j,(' and of `seg%d`'%(j-1) if j>1 else ''),j,VTXT,prem,j,VTXT))
    hs=' → '.join('H%d'%j for j in range(1,nh+1))
    intro=' '.join('h%d'%j for j in range(1,nh+1))
    chain='h1 a hF'
    steps_txt='    have l1 := h1 a hF\n'
    for j in range(2,nh+1): steps_txt+='    have l%d := h%d a hF l%d\n'%(j,j,j-1)
    arg='(fun i j => w.val.testBit (16 * i.val + j.val))' if form=='w' else 'rows'
    out.append('''theorem main : %s → %s.H%s := by
  intro %s %s
  have hS : ∀ a : Nat → Bool, (∀ cl ∈ baseF, validCl a cl) → ∀ cl ∈ seg%d, validCl a cl := by
    intro a hF
%s    exact l%d
  have hc := glue_all hS %s
  dsimp only [HasClique, edgeBit] at hc
  exact hc
'''%(hs,pmod.replace('OMAReductions.','OMA.'),pk,intro,'w' if form=='w' else 'rows',nh,steps_txt,nh,arg))
    out.append('end %s\n'%ns)
    return '\n'.join(out)

def reduction_file_cube(pid,rn,n,mask,gname,units,segs):
    """cube instance without symmetry. units: list of (row,col,bool). target: ∀ rows, rows r c = b → ... → clique"""
    lines=open(SIB,encoding='utf-8').read().split('\n')
    fwtxt='\n'.join(lines[4:601])   # core + Ramsey clauses + ramseyClauses_sound
    if gname=='B': fwtxt=fwtxt.replace('0xcb94e332f53ae143a3b6933356490b','0xacb96354eb266b51b2b6553699403b')
    fwtxt=privatize(fwtxt)
    m=re.match(r'(.*\.R\d+)\.H(\d+)$',pid); pred,pk=m.group(1),m.group(2)
    pmod='OMAReductions.R_'+re.sub(r'[^A-Za-z0-9]','_',pred)
    ns='OMA.R_'+re.sub(r'[^A-Za-z0-9]','_',pid)+'_R%d'%rn
    fin=segs[-1]; bits,params=seg_params(fin); nh=len(segs)-1
    out=['import %s\nimport Mathlib\n'%pmod]
    out.append('/-! Splits one cube of a gluing instance of the R(4,5) proof into consecutive segments of a single\nresolution refutation. `baseF` is the CNF of the instance (Ramsey clauses and the unit clauses of the cube);\neach hypothesis states that an explicit list of clauses follows from the previous ones; the last segment,\nwhich derives the empty clause, is replayed in this file. -/\n')
    out.append('namespace %s\n'%ns)
    out.append(fwtxt)
    ucl=['(%d,0)'%(1<<(r*16+c)) if b else '(0,%d)'%(1<<(r*16+c)) for r,c,b in units]
    out.append('private def units : List (Nat × Nat) := [%s]'%(','.join(ucl)))
    out.append('private def baseF : List (Nat × Nat) :=\n  ramseyClauses %d %d ++ units'%(n,mask))
    for j in range(1,nh+1):
        out.append(seg_list_defs(j,segs[j-1]['Lout']))
    out.append(chunk_text('g0',fin['toks'],bits))
    cubehyps=' '.join('(c%d : rows %d %d = %s)'%(i,r,c,'true' if b else 'false') for i,(r,c,b) in enumerate(units))
    cases=' | '.join('rfl' for _ in units)
    bullets='\n'.join('  · exact ⟨by decide, %d, Or.%s ⟨by decide, by have h := ha %d %d; simp at h; exact h.trans c%d⟩⟩'%(r*16+c,'inl' if b else 'inr',r,c,i) for i,(r,c,b) in enumerate(units))
    out.append('''private lemma units_ok (rows : Fin %d → Fin 16 → Bool) %s
    (a : Nat → Bool) (ha : ∀ (i : Fin %d) (j : Fin 16), a (i.val * 16 + j.val) = rows i j) :
    ∀ cl ∈ units, validCl a cl := by
  intro cl hcl
  unfold units at hcl
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hcl
  rcases hcl with %s
%s
private def checkFinal (depth tokBits tokMask perChunkM1 steps chainFuel fMask : Nat) (chunks : List Nat) : Bool :=
  match loadTree depth (filterMask fMask baseF ++ seg%d) with
  | none => false
  | some t => runSteps tokBits tokMask perChunkM1 t (.mk 0 0 chunks) steps chainFuel
set_option maxRecDepth 2000000 in
private lemma chk_final : checkFinal %s 0x%x chunks_g0 = true := by
  decide +kernel
private lemma glue_all (hS : ∀ a : Nat → Bool, (∀ cl ∈ baseF, validCl a cl) → ∀ cl ∈ seg%d, validCl a cl)
    (rows : Fin %d → Fin 16 → Bool) %s : HasClique %d %d rows := by
  by_contra hNo
  let a0 : Nat → Bool := fun v =>
    if h : v < %d * 16 then rows ⟨v / 16, by omega⟩ ⟨v %% 16, by omega⟩ else false
  have ha0 : ∀ (i : Fin %d) (j : Fin 16), a0 (i.val * 16 + j.val) = rows i j := by
    intro i j
    have hlt : i.val * 16 + j.val < %d * 16 := by have := i.isLt; have := j.isLt; omega
    simp only [a0, hlt, ↓reduceDIte]
    have hdiv : (i.val * 16 + j.val) / 16 = i.val := by have := j.isLt; omega
    have hmod : (i.val * 16 + j.val) %% 16 = j.val := by have := j.isLt; omega
    congr 1 <;> exact Fin.ext (by assumption)
  have hRam := ramseyClauses_sound ha0 hNo
  have hF : ∀ cl ∈ baseF, validCl a0 cl := by
    intro cl hcl
    unfold baseF at hcl
    rw [List.mem_append] at hcl
    rcases hcl with h1 | h2
    · exact (hRam cl h1).1
    · exact units_ok rows %s a0 ha0 cl h2
  have hL := hS a0 hF
  have hAll : ∀ cl ∈ filterMask 0x%x baseF ++ seg%d, validCl a0 cl := by
    intro cl hcl
    rw [List.mem_append] at hcl
    rcases hcl with h1 | h2
    · exact hF cl (mem_filterMask h1)
    · exact hL cl h2
  have hc := chk_final
  unfold checkFinal at hc
  cases hload : loadTree %s (filterMask 0x%x baseF ++ seg%d) with
  | none => rw [hload] at hc; cases hc
  | some t =>
    rw [hload] at hc
    exact runSteps_sound _ t _ _ (loadTree_all hAll hload) hc
'''%(n,cubehyps,n,cases,bullets,nh,params,fin['fmask'],nh,n,cubehyps,n,mask,n,n,n,' '.join('c%d'%i for i in range(len(units))),fin['fmask'],nh,params.split()[0],fin['fmask'],nh))
    for j in range(1,nh+1):
        prem=''.join('    (∀ cl ∈ seg%d, %s) →\n'%(j-1,VTXT) for _ in ([0] if j>1 else []))
        out.append('/-- Segment %d: the clauses of `seg%d` are consequences of the instance CNF%s. -/\ndef H%d : Prop :=\n  ∀ a : Nat → Bool,\n    (∀ cl ∈ baseF, %s) →\n%s    ∀ cl ∈ seg%d, %s'%(j,j,(' and of `seg%d`'%(j-1) if j>1 else ''),j,VTXT,prem,j,VTXT))
    hs=' → '.join('H%d'%j for j in range(1,nh+1))
    intro=' '.join('h%d'%j for j in range(1,nh+1))
    steps_txt='    have l1 := h1 a hF\n'
    for j in range(2,nh+1): steps_txt+='    have l%d := h%d a hF l%d\n'%(j,j,j-1)
    out.append('''theorem main : %s → %s.H%s := by
  intro %s rows %s
  have hS : ∀ a : Nat → Bool, (∀ cl ∈ baseF, validCl a cl) → ∀ cl ∈ seg%d, validCl a cl := by
    intro a hF
%s    exact l%d
  have hc := glue_all hS rows %s
  dsimp only [HasClique, edgeBit] at hc
  exact hc
'''%(hs,pmod.replace('OMAReductions.','OMA.'),pk,intro,' '.join('c%d'%i for i in range(len(units))),nh,steps_txt,nh,' '.join('c%d'%i for i in range(len(units)))))
    out.append('end %s\n'%ns)
    return '\n'.join(out)

def step_file2(redid,k,seg,first):
    t=step_file(redid,k,seg) if not first else step_file(redid,1,seg)
    if first and k!=1:
        t=t.replace('.H1 := by\n  intro a hF\n','.H%d := by\n  intro a hF\n'%k)
    return t
def reduction_file_multi(pid,rn,insts):
    """insts: list of (n,mask,gname,a,segs) each with exactly 2 hypotheses (3 segments). target: ∀ p ∈ [(n,mask),..], ∀ rows : Fin p.1 → ..."""
    gname=insts[0][2]
    lines=open(SIB,encoding='utf-8').read().split('\n')
    fwtxt='\n'.join(lines[4:1115])
    if gname=='B': fwtxt=fwtxt.replace('0xcb94e332f53ae143a3b6933356490b','0xacb96354eb266b51b2b6553699403b')
    fwtxt=privatize(fwtxt)
    m=re.match(r'(.*\.R\d+)\.H(\d+)$',pid); pred,pk=m.group(1),m.group(2)
    pmod='OMAReductions.R_'+re.sub(r'[^A-Za-z0-9]','_',pred)
    ns='OMA.R_'+re.sub(r'[^A-Za-z0-9]','_',pid)+'_R%d'%rn
    out=['import %s\nimport Mathlib\n'%pmod]
    out.append('/-! Splits the gluing instances of this step (one per listed graph) into consecutive segments of resolution\nrefutations. For each instance, `baseF_x` is its CNF (Ramsey clauses and lex-leader symmetry clauses); each\nhypothesis states that an explicit list of clauses follows from the previous ones; the last segment of each\nrefutation, which derives the empty clause, is replayed in this file. -/\n')
    out.append('namespace %s\n'%ns)
    out.append(fwtxt)
    hdefs=[]; hk=0; glue=[]
    for ti,(n,mask,gn,a,segs) in enumerate(insts):
        t='ab'[ti]; depth=a[3]
        aL,aG,specs,R,S,nv=build(n,mask,gn,depth)
        fin=segs[-1]; bits,params=seg_params(fin); nh=len(segs)-1; assert nh==2
        out.append('private def autsL_%s : List (List Nat) := [\n%s\n]'%(t,',\n'.join('['+','.join(map(str,p))+']' for p in aL)))
        out.append('private def autsG_%s : List (List Nat) := [\n%s\n]'%(t,',\n'.join('['+','.join(map(str,p))+']' for p in aG)))
        out.append('private def specs_%s : List (Nat × Nat × Nat) := [\n%s\n]'%(t,hexlist(['(%d,%d,%d)'%s for s in specs],16)))
        out.append('private def baseF_%s : List (Nat × Nat) :=\n  ramseyClauses %d %d ++ symClausesAux %d autsL_%s autsG_%s specs_%s (%d * 16)'%(t,n,mask,n,t,t,t,n))
        for j in (1,2):
            out.append(seg_list_defs(j,segs[j-1]['Lout']).replace('seg%d'%j,'seg%s%d'%(t,j)))
        out.append(chunk_text(t,fin['toks'],bits))
        out.append('private lemma autL_ok_%s : autsL_%s.all (checkAuto %d %d) = true := by decide +kernel'%(t,t,n,mask))
        out.append('private lemma autG_ok_%s : autsG_%s.all (checkAuto 16 g16Mask) = true := by decide +kernel'%(t,t))
        out.append('private lemma spec_ok_%s : specs_%s.all (fun sp => decide (sp.1 < autsL_%s.length) && decide (sp.2.1 < autsG_%s.length)) = true := by decide +kernel'%(t,t,t,t))
        out.append('''private def checkFinal_%(t)s (depth tokBits tokMask perChunkM1 steps chainFuel fMask : Nat) (chunks : List Nat) : Bool :=
  match loadTree depth (filterMask fMask baseF_%(t)s ++ seg%(t)s2) with
  | none => false
  | some t => runSteps tokBits tokMask perChunkM1 t (.mk 0 0 chunks) steps chainFuel
set_option maxRecDepth 2000000 in
private lemma chk_final_%(t)s : checkFinal_%(t)s %(params)s 0x%(fm)x chunks_%(t)s = true := by
  decide +kernel
private lemma glue_all_%(t)s (hS : ∀ a : Nat → Bool, (∀ cl ∈ baseF_%(t)s, validCl a cl) → ∀ cl ∈ seg%(t)s2, validCl a cl)
    (rows : Fin %(n)d → Fin 16 → Bool) : HasClique %(n)d %(mask)d rows := by
  obtain ⟨rows', hlift, hLex⟩ := exists_lexmax_orbit %(n)d %(mask)d rows
  apply hlift
  by_contra hNo
  let a0 : Nat → Bool := fun v =>
    if h : v < %(n)d * 16 then rows' ⟨v / 16, by omega⟩ ⟨v %% 16, by omega⟩ else false
  have ha0 : ∀ (i : Fin %(n)d) (j : Fin 16), a0 (i.val * 16 + j.val) = rows' i j := by
    intro i j
    have hlt : i.val * 16 + j.val < %(n)d * 16 := by have := i.isLt; have := j.isLt; omega
    simp only [a0, hlt, ↓reduceDIte]
    have hdiv : (i.val * 16 + j.val) / 16 = i.val := by have := j.isLt; omega
    have hmod : (i.val * 16 + j.val) %% 16 = j.val := by have := j.isLt; omega
    congr 1 <;> exact Fin.ext (by assumption)
  have hSpec' : ∀ sp ∈ specs_%(t)s, sp.1 < autsL_%(t)s.length ∧ sp.2.1 < autsG_%(t)s.length := by
    intro sp hsp
    have h1 := List.all_eq_true.mp spec_ok_%(t)s sp hsp
    rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at h1
    exact h1
  obtain ⟨aExt, hAgree, hSym⟩ := symClausesAux_sound hLex autL_ok_%(t)s autG_ok_%(t)s specs_%(t)s (%(n)d * 16) a0 le_rfl ha0 hSpec'
  have hRam := ramseyClauses_sound ha0 hNo
  have hF : ∀ cl ∈ baseF_%(t)s, validCl aExt cl := by
    intro cl hcl
    unfold baseF_%(t)s at hcl
    rw [List.mem_append] at hcl
    rcases hcl with h1 | h2
    · exact validCl_agree (hRam cl h1).1 (hRam cl h1).2 hAgree
    · exact hSym cl h2
  have hL := hS aExt hF
  have hAll : ∀ cl ∈ filterMask 0x%(fm)x baseF_%(t)s ++ seg%(t)s2, validCl aExt cl := by
    intro cl hcl
    rw [List.mem_append] at hcl
    rcases hcl with h1 | h2
    · exact hF cl (mem_filterMask h1)
    · exact hL cl h2
  have hc := chk_final_%(t)s
  unfold checkFinal_%(t)s at hc
  cases hload : loadTree %(d)s (filterMask 0x%(fm)x baseF_%(t)s ++ seg%(t)s2) with
  | none => rw [hload] at hc; cases hc
  | some t =>
    rw [hload] at hc
    exact runSteps_sound _ t _ _ (loadTree_all hAll hload) hc
'''%dict(t=t,params=params,fm=fin['fmask'],n=n,mask=mask,d=params.split()[0]))
        hdefs.append('/-- Instance %s (graph mask %d), segment 1. -/\ndef H%d : Prop :=\n  ∀ a : Nat → Bool,\n    (∀ cl ∈ baseF_%s, %s) →\n    ∀ cl ∈ seg%s1, %s'%(t,mask,hk+1,t,VTXT,t,VTXT))
        hdefs.append('/-- Instance %s (graph mask %d), segment 2. -/\ndef H%d : Prop :=\n  ∀ a : Nat → Bool,\n    (∀ cl ∈ baseF_%s, %s) →\n    (∀ cl ∈ seg%s1, %s) →\n    ∀ cl ∈ seg%s2, %s'%(t,mask,hk+2,t,VTXT,t,VTXT,t,VTXT))
        glue.append((t,hk+1,hk+2,n,mask)); hk+=2
    out+=hdefs
    hs=' → '.join('H%d'%j for j in range(1,hk+1))
    intro=' '.join('h%d'%j for j in range(1,hk+1))
    cases=' | '.join('rfl' for _ in insts)
    bl=''
    for (t,k1,k2,n,mask) in glue:
        bl+='''  · have hc := glue_all_%s (fun a hF => h%d a hF (h%d a hF)) rows
    dsimp only [HasClique, edgeBit] at hc
    exact hc
'''%(t,k2,k1)
    out.append('''theorem main : %s → %s.H%s := by
  intro %s p hp rows
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with %s
%s'''%(hs,pmod.replace('OMAReductions.','OMA.'),pk,intro,cases,bl))
    out.append('end %s\n'%ns)
    return '\n'.join(out)
