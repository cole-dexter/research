import TriangleGraph
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Finset.Prod

/-! Attainment of the lower exact envelope using complements of disjoint
complete bipartite graphs.
Co-authors and owners: Cole Dexter and GPT 6.2 Astra. -/

namespace TriangleRegular
open Finset SimpleGraph

abbrev TwinVertex (m x : ℕ) := Fin m × (Bool × Fin x)

/-- The complement of m disjoint copies of the x-by-x complete bipartite graph. -/
def twinComplement (m x : ℕ) : SimpleGraph (TwinVertex m x) where
  Adj v w := v ≠ w ∧ (v.1 ≠ w.1 ∨ v.2.1 = w.2.1)
  symm := ⟨by rintro v w ⟨h,h'⟩; exact ⟨h.symm,h'.imp Ne.symm Eq.symm⟩⟩
  loopless := ⟨by intro v h; exact h.1 rfl⟩

instance (m x : ℕ) : DecidableRel (twinComplement m x).Adj :=
  fun _ _ => inferInstanceAs (Decidable (_ ≠ _ ∧ (_ ≠ _ ∨ _ = _)))

private def twinHoles {m x : ℕ} (v : TwinVertex m x) : Finset (TwinVertex m x) :=
  {v.1} ×ˢ ({!v.2.1} ×ˢ univ)

private theorem twinHoleCard {m x : ℕ} (v : TwinVertex m x) : (twinHoles v).card=x := by
  simp [twinHoles]

private theorem twinRow {m x : ℕ} (v : TwinVertex m x) :
    closedRow (twinComplement m x) v = univ \ twinHoles v := by
  ext w
  simp only [mem_closedRow,mem_sdiff,mem_univ,true_and,twinHoles,mem_product,mem_singleton]
  change w=v ∨ v≠w ∧ (v.1≠w.1 ∨ v.2.1=w.2.1) ↔ ¬(w.1=v.1 ∧ w.2.1=(!v.2.1) ∧ True)
  by_cases h : v=w
  · subst w; cases v.2.1 <;> simp
  · have hn := Ne.symm h
    cases v.2.1 <;> cases w.2.1 <;> simp [h,hn] <;> tauto

private theorem twinRowLoss {m x : ℕ} (v : TwinVertex m x) :
    rowLoss (closedRow (twinComplement m x)) v = (m-1)*2*x*x := by
  let G := twinComplement m x
  let S := closedRow G v
  have diff (u : TwinVertex m x) (hu : u∈S) :
      (closedRow G u \ S).card = if u.1=v.1 then 0 else x := by
    by_cases h : u.1=v.1
    · have side : u.2.1=v.2.1 := by
        rcases (mem_closedRow G).mp hu with he | he
        · rw [he]
        · exact (he.2.resolve_left (fun ne => ne h.symm)).symm
      have equal : twinHoles u=twinHoles v := by simp [twinHoles,h,side]
      simp [S,G,twinRow,equal,h]
    · have sets : closedRow G u \ S = twinHoles v := by
        ext w
        simp only [S,G,twinRow,mem_sdiff,mem_univ,true_and,not_not]
        constructor
        · exact And.right
        · intro hv
          refine ⟨?_,hv⟩
          intro hwu
          have hu' := (mem_product.mp hwu).1
          have hv' := (mem_product.mp hv).1
          exact h ((mem_singleton.mp hu').symm.trans (mem_singleton.mp hv'))
      rw [sets,twinHoleCard,if_neg h]
  have outside : S.filter (fun u => u.1≠v.1) =
      (univ.erase v.1) ×ˢ (univ : Finset (Bool × Fin x)) := by
    ext w
    simp only [S,G,twinRow,mem_filter,mem_sdiff,mem_univ,true_and,mem_product,mem_erase,and_true]
    constructor
    · exact And.right
    · intro h
      refine ⟨?_,h⟩
      exact fun hw => h (mem_singleton.mp (mem_product.mp hw).1)
  change (∑ u ∈ S, (closedRow G u \ S).card) = _
  rw [sum_congr rfl diff]
  have hIf (u : TwinVertex m x) : (if u.1=v.1 then 0 else x) = (if u.1≠v.1 then x else 0) := by
    by_cases h : u.1=v.1 <;> simp [h]
  simp_rw [hIf]
  rw [←sum_filter,outside]
  simp [Fintype.card_prod,mul_assoc]

/-- With m+2 copies and side size x+1, the triangle deficit is exactly
(m+1)(x+1)^2. This realizes the lower of the two sharp endpoints. -/
theorem twinComplement_parameters (m t : ℕ) :
    let x := t+1
    let r := (2*m+3)*x-1
    let δ := (m+1)*x^2
    IsTriangleRegular (twinComplement (m+2) x) r (r.choose 2-δ) ∧
      r*x = 2*δ+x*(x-1) := by
  let x := t+1
  let r := (2*m+3)*x-1
  let δ := (m+1)*x^2
  let G := twinComplement (m+2) x
  have xp : 0<x := Nat.succ_pos _
  have pr : 0<(2*m+3)*x := Nat.mul_pos (by omega) xp
  have rs : r+1=(2*m+3)*x := by dsimp [r]; omega
  have degree (v : TwinVertex (m+2) x) : G.degree v=r := by
    have c := card_closedRow G v
    have eq := card_sdiff_add_card_eq_card (s:=twinHoles v) (t:=univ) (subset_univ _)
    rw [←twinRow,twinHoleCard,card_univ] at eq
    change (closedRow G v).card + x = _ at eq
    simp only [TwinVertex,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool] at eq
    nlinarith
  have dp : 0<δ := Nat.mul_pos (Nat.succ_pos m) (pow_pos xp _)
  refine ⟨⟨degree,?_⟩,?_⟩
  · intro v
    have num := closedRow_loss G r degree v
    change rowLoss (closedRow G) v = _ at num
    rw [twinRowLoss] at num
    have ed : 2*δ=(m+2-1)*2*x*x := by change 2*((m+1)*x^2)=(m+1)*2*x*x; ring
    change trianglesAt G v = r.choose 2 - δ
    omega
  · change r*x=2*δ+x*(x-1)
    have sx : x-1=t := by rfl
    rw [sx]
    dsimp only [δ]
    have eq := congrArg (·*x) rs
    dsimp only [x] at *
    nlinarith only [eq]

end TriangleRegular
