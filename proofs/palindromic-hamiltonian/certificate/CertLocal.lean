/- Co-authors and owners: Cole Dexter and GPT 6.2 Astra. -/
import CertMasks

namespace PalindromeHamiltonian.Certificate

structure CertRow where
  k : Nat
  c : Nat
  mask : Nat
  val : Nat
  deriving DecidableEq, Repr

structure CertEdge where
  g : Nat
  a : Nat
  b : Nat
  child : Nat
  deriving DecidableEq, Repr

def allCodes (f : Nat → Bool) : Bool := (List.range 24).all f

theorem allCodes_iff (f : Nat → Bool) : allCodes f ↔ ∀ i : Fin 24, f i.val := by
  simp only [allCodes,List.all_eq_true,List.mem_range]
  exact ⟨fun h i => h i.val i.isLt,fun h i hi => h ⟨i,hi⟩⟩

def penult (p g : Nat) : Nat := mulCode p (invCode g)
theorem penult_lt {p g : Nat} (hp:p<24) (hg:g<24) : penult p g < 24 := mulCode_lt hp (invCode_lt hg)

theorem asElem_penult {p g : Nat} (hp:p<24) (hg:g<24) :
    asElem (penult p g) = asElem p * (asElem g)⁻¹ := by
  rw [penult,asElem_mul hp (invCode_lt hg),asElem_inv hg]

def choices (r : CertRow) : List Nat := (List.range 24).filter fun i =>
  let p := repCode r.c
  let j := penult p i
  insideBit r.mask p i && insideBit r.mask p j && (i != j)

noncomputable def value (r : CertRow) := count r.k (maskSet r.mask) 1 (asElem (repCode r.c))

noncomputable def interior (r : CertRow) :=
  ((maskSet r.mask).erase 1).erase (asElem (repCode r.c))

theorem mem_choices {r : CertRow} (hc : r.c<4) {i : Nat} : i∈choices r ↔
    i<24 ∧ asElem i ∈ eligible (interior r) (asElem (repCode r.c)) := by
  have hp := (repCode_spec hc).1
  simp only [choices,List.mem_filter,List.mem_range,Bool.and_eq_true,bne_iff_ne]
  apply and_congr_right
  intro hi
  have hj := penult_lt hp hi
  rw [eligible,Finset.mem_filter]
  simp only [Finset.mem_univ,true_and,interior,←asElem_penult hp hi,mem_inside hp hi,mem_inside hp hj,
    ne_eq,asElem_inj hi hj]
  tauto

theorem choice_sum (r : CertRow) (hc : r.c<4) (F : FourLetters → Nat) :
    (∑ g ∈ eligible (interior r) (asElem (repCode r.c)), F g) =
        ((choices r).map (fun i => F (asElem i))).sum := by
  let L := (choices r).map asElem
  have Lset : L.toFinset = eligible (interior r) (asElem (repCode r.c)) := by
    ext z
    simp only [L,List.mem_toFinset,List.mem_map]
    constructor
    · rintro ⟨i,h,rfl⟩
      exact ((mem_choices hc).mp h).2
    · intro h
      obtain ⟨i,rfl⟩ := element.surjective z
      exact ⟨i.val,(mem_choices hc).mpr ⟨i.isLt,asElem_fin i ▸ h⟩,asElem_fin i⟩
  have nd : L.Nodup := by
    apply List.Nodup.map_on _ ((List.nodup_range.filter _))
    intro a ha b hb h
    exact (asElem_inj ((mem_choices hc).mp ha).1 ((mem_choices hc).mp hb).1).mp h
  rw [←Lset,List.sum_toFinset F nd]
  simp [L,List.map_map,Function.comp_def]

def trueRow (r : CertRow) : Bool :=
  r.c < 4 && r.mask.testBit 0 && r.mask.testBit (repCode r.c)

def checkBase (r : CertRow) : Bool :=
  allCodes fun i => r.mask.testBit i == (i==0 || i==repCode r.c)

def checkEdge (r dst : CertRow) (e : CertEdge) : Bool :=
  let p := repCode r.c
  let q := repCode dst.c
  let l := affCode e.a e.b e.g
  let u := affCode e.a e.b (penult p e.g)
  (e.a<24 && e.b<24 && e.g<24 && dst.c<4 && dst.k+1 == r.k) &&
  ((l==0 && u==q) || (u==0 && l==q)) &&
  allCodes fun i => insideBit r.mask p i == dst.mask.testBit (affCode e.a e.b i)

def checkRow (rows : Nat → CertRow) (edges : Nat → List CertEdge) (idx : Nat) : Bool :=
  let r := rows idx
  let es := edges idx
  trueRow r && if r.k=0 then es.isEmpty && r.val==1 && checkBase r else
    es.map CertEdge.g == choices r &&
    es.all (fun e => e.child < idx && checkEdge r (rows e.child) e) &&
    r.val == (es.map (fun e => (rows e.child).val)).sum

end PalindromeHamiltonian.Certificate
