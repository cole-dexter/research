import pickle,sys,re
which=sys.argv[1]; target=sys.argv[2]   # target: R2H3 | R1H4 | testH2
total,gates,top=pickle.load(open(which+'.cert','rb'))
SRC='/home/user/oma-w3/proofs/Green14.W_3_15.R1.H2.R1.H2.R2.H2.lean'
s=open(SRC).read()
ns_old='OMA.W315Endpoint122'
marker='set_option maxHeartbeats 0 in\nset_option maxRecDepth 12000 in\nprivate def gate0'
prefix=s.split(marker)[0]
KEY=20 if total < 2**20 else 24
ENT=KEY+8
if KEY!=20:
    a='''  let value := (codes[i/64]! >>> (28*(i%64))) % 2^28
  (value % 2^20, value >>> 20)'''
    assert a in prefix
    prefix=prefix.replace(a,f'''  let value := (codes[i/64]! >>> ({ENT}*(i%64))) % 2^{ENT}
  (value % 2^{KEY}, value >>> {KEY})''')
init={'h2':'choose (erase initial 107) 105','h3':'erase (erase initial 107) 105'}[which]
a='private def initial0 := choose (erase initial 107) 105'
assert a in prefix
prefix=prefix.replace(a,'private def initial0 := '+init)
def pack(tape):
    words=[]
    for j in range(0,len(tape),128):
        w=0
        for k,b in enumerate(tape[j:j+128]): w|=b<<(8*k)
        words.append(w)
    return words
out=[]
for k,g in enumerate(gates):
    start,stop,may,red,tape,n=g
    arr=', '.join(hex(w) for w in pack(tape))
    out.append(f'set_option maxHeartbeats 0 in\nset_option maxRecDepth 12000 in\nprivate def gate{k} : Gate :=\n  gateOfSlice {start} {stop} {hex(may)} {hex(red)} #[{arr}] {n} (by decide +kernel)\n')
keys=sorted(top)
codes=[]
for j in range(0,len(keys),64):
    w=0
    for k,key in enumerate(keys[j:j+64]):
        assert key < 2**KEY and top[key] < 256
        w|=(key | (top[key]<<KEY))<<(ENT*k)
    codes.append(w)
glist=', '.join(f'gate{k}' for k in range(len(gates)))
tail=f'''private def gates0 : Array Gate := #[{glist}]
private def instructions0 : Array Nat := #[{', '.join(hex(w) for w in codes)}]
private def top0 := actions (sparseWord instructions0 {len(keys)}) {total}

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private theorem checked0 : verifyWith top0 gates0 initial0 192 0 ≠ 0 := by decide +kernel

private theorem closedLeaf : Closed initial0 :=
  verifyWith_sound top0 gates0 (actions_sound (sparseWord instructions0 {len(keys)}) {total})
    192 initial0 0 checked0

'''
body=prefix+'\n'.join(out)+'\n'+tail
if target=='testH2':
    ns='OMA.W315Endpoint122'
    fin=s.split('private theorem finish')[1]
    text=body+'private theorem finish'+fin
    path='/home/user/oma-w3/.oma/scratch/w315/testH2.lean'
else:
    if target=='R2H3':
        ns='OMA.W315Endpoint122BlueBoth'; imp='OMAReductions.R_Green14_W_3_15_R1_H2_R1_H2_R2'; idn='Green14.W_3_15.R1.H2.R1.H2.R2.H3'
        form='stated for colourings r of Fin 217, with conclusion a blue 14-term progression ending just before 217'
        fin=f'''end {ns}

theorem OMA.solution : OMA.R_Green14_W_3_15_R1_H2_R1_H2_R2.H3 := by
  intro r h108 h122 gap h107 h105 noRed noBlue
  let c (i : ℕ) := if h : i < 217 then r ⟨i,h⟩ else false
  have agree (i : Fin 217) : c i.val = r i := by simp [c,i.isLt]
  have hEnd : c 217 = false := by simp [c]
  have h108' : c 108 = true := (agree 108).trans h108
  have h122' : c 122 = true := (agree 122).trans h122
  have h107' : c 107 = false := (agree 107).trans h107
  have h105' : c 105 = false := (agree 105).trans h105
  have between (i : ℕ) (hl : 108 < i) (hu : i < 122) : c i = false := by
    exact (agree ⟨i,by omega⟩).trans (gap ⟨i,by omega⟩ hl hu)
  apply {ns}.endpoint_blocked_blue r c agree hEnd noRed noBlue
  apply {ns}.force122 c h108' h122' hEnd between
  intro red blue starting
  have absent107 : ¬ {ns}.HasRed c 107 := fun h => Bool.false_ne_true (h107'.symm.trans h.2)
  have absent105 : ¬ {ns}.HasRed c 105 := fun h => Bool.false_ne_true (h105'.symm.trans h.2)
  exact {ns}.closedLeaf c red blue
    ({ns}.erase_compatible ({ns}.erase_compatible starting absent107) absent105)
'''
    else:
        ns='OMA.W315Fork122Case4'; imp='OMAReductions.R_Green14_W_3_15_R1_H2_R1_H2_R1'; idn='Green14.W_3_15.R1.H2.R1.H2.R1.H4'
        form='stated for colourings c of Nat, with conclusion a monochromatic progression inside 0..217'
        fin=f'''end {ns}

theorem OMA.solution : OMA.R_Green14_W_3_15_R1_H2_R1_H2_R1.H4 := by
  intro c h108 h122 hEnd between side
  apply {ns}.force122 c h108 h122 hEnd between
  intro red blue starting
  have absent107 : ¬ {ns}.HasRed c 107 := fun h => Bool.false_ne_true (side.1.symm.trans h.2)
  have absent105 : ¬ {ns}.HasRed c 105 := fun h => Bool.false_ne_true (side.2.symm.trans h.2)
  exact {ns}.closedLeaf c red blue
    ({ns}.erase_compatible ({ns}.erase_compatible starting absent107) absent105)
'''
    hdr=f'''import {imp}
import Mathlib

/-!
# Step {idn}: red 108 and 122, blue 109..121, blue 107 and 105

Every 2-colouring of 0..217 with 108 and 122 red, 109..121 blue, 217 blue, 107 blue and
105 blue contains a red 3-term or a blue 15-term arithmetic progression ({form}).

The proof is a new exhaustive search of {total} branch points, checked by the kernel in
{len(gates)} independent blocks (the gates) plus a top-level pass. The search state keeps the set
of sites that may still be red; a 15-term progression with no such site is a conflict, one with
a single site forces that site red, and a red site removes every site that would complete a red
3-term progression. When nothing is forced the certificate names the site to branch on.

The verifier (State, choose, erase, inspect, verifyWith, Gate) and its soundness proof are taken
unchanged from the merged proof of the sibling step Green14.W_3_15.R1.H2.R1.H2.R2.H2 by @Genbox
(pull request 37885 of lefttosolve2/open-math-agents). New here: the starting state (107 and
105 both blue), the search tree and its certificate (gates, instruction table), and the final
theorem. The branching rule used to generate the tree: among the progressions with the fewest
remaining sites, branch on the site occurring in most of them, nearest to 115.
The underlying van der Waerden number w(3,15) = 218 is due to Ahmed, Kullmann and Snevily.
-/

'''
    body=body.replace('import OMAReductions.R_Green14_W_3_15_R1_H2_R1_H2_R2\nimport Mathlib\n\n','',1)
    assert body.count(ns_old)==1
    body=body.replace(ns_old,ns)
    text=hdr+body+fin
    path=f'/home/user/oma-w3/proofs/{idn}.lean'
assert '"' not in text
open(path,'w').write(text)
print(path,len(text),'gates',len(gates),'KEY',KEY)
