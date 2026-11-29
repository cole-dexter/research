import TriangleGraph
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Finset.Prod

/-! Complements of disjoint cocktail-party graphs, of even missing degree.
Co-authors and owners: Cole Dexter and GPT 6.2 Astra. -/

namespace TriangleRegular.FirstOffset
open Finset SimpleGraph

abbrev CocktailVertex (m x : ℕ) := Fin m × (Fin x × Bool)

/-- The complement of m disjoint cocktail-party graphs on 2x vertices. Within each group only the two vertices with the same pair label are adjacent. -/
def cocktailComplement (m x : ℕ) : SimpleGraph (CocktailVertex m x) where
  Adj v w := v ≠ w ∧ (v.1 ≠ w.1 ∨ v.2.1 = w.2.1)
  symm := ⟨by rintro v w ⟨h,h'⟩; exact ⟨h.symm,h'.imp Ne.symm Eq.symm⟩⟩
  loopless := ⟨by intro v h; exact h.1 rfl⟩

instance (m x : ℕ) : DecidableRel (cocktailComplement m x).Adj :=
  fun _ _ => inferInstanceAs (Decidable (_ ≠ _ ∧ (_ ≠ _ ∨ _ = _)))

private def cocktailHoles {m x : ℕ} (v : CocktailVertex m x) : Finset (CocktailVertex m x) :=
  {v.1} ×ˢ ((univ.erase v.2.1) ×ˢ univ)

private theorem cocktailHoleCard {m x : ℕ} (v : CocktailVertex m x) : (cocktailHoles v).card=(x-1)*2 := by
  simp [cocktailHoles]

private theorem cocktailRow {m x : ℕ} (v : CocktailVertex m x) :
    closedRow (cocktailComplement m x) v = univ \ cocktailHoles v := by
  ext w
  simp only [mem_closedRow,mem_sdiff,mem_univ,true_and,cocktailHoles,mem_product,mem_erase,
    mem_singleton,and_true]
  change w=v ∨ v≠w ∧ (v.1≠w.1 ∨ v.2.1=w.2.1) ↔ ¬(w.1=v.1 ∧ w.2.1≠v.2.1)
  by_cases h : v=w
  · subst w; simp
  · have hn := Ne.symm h
    simp [h,hn,eq_comm]; tauto

private theorem cocktailRowLoss {m x : ℕ} (v : CocktailVertex m x) :
    rowLoss (closedRow (cocktailComplement m x)) v = (m-1)*(x*2)*((x-1)*2) := by
  let G := cocktailComplement m x
  let S := closedRow G v
  have diff (u : CocktailVertex m x) (hu : u∈S) :
      (closedRow G u \ S).card = if u.1=v.1 then 0 else (x-1)*2 := by
    by_cases h : u.1=v.1
    · have side : u.2.1=v.2.1 := by
        rcases (mem_closedRow G).mp hu with he | he
        · rw [he]
        · exact (he.2.resolve_left (fun ne => ne h.symm)).symm
      have equal : cocktailHoles u=cocktailHoles v := by simp [cocktailHoles,h,side]
      simp [S,G,cocktailRow,equal,h]
    · have sets : closedRow G u \ S = cocktailHoles v := by
        ext w
        simp only [S,G,cocktailRow,mem_sdiff,mem_univ,true_and,not_not]
        constructor
        · exact And.right
        · intro hv
          refine ⟨?_,hv⟩
          intro hwu
          have hu' := (mem_product.mp hwu).1
          have hv' := (mem_product.mp hv).1
          exact h ((mem_singleton.mp hu').symm.trans (mem_singleton.mp hv'))
      rw [sets,cocktailHoleCard,if_neg h]
  have outside : S.filter (fun u => u.1≠v.1) =
      (univ.erase v.1) ×ˢ (univ : Finset (Fin x × Bool)) := by
    ext w
    simp only [S,G,cocktailRow,mem_filter,mem_sdiff,mem_univ,true_and,mem_product,mem_erase,and_true]
    constructor
    · exact And.right
    · intro h
      refine ⟨?_,h⟩
      exact fun hw => h (mem_singleton.mp (mem_product.mp hw).1)
  change (∑ u ∈ S, (closedRow G u \ S).card) = _
  rw [sum_congr rfl diff]
  have hIf (u : CocktailVertex m x) : (if u.1=v.1 then 0 else (x-1)*2) = (if u.1≠v.1 then (x-1)*2 else 0) := by
    by_cases h : u.1=v.1 <;> simp [h]
  simp_rw [hIf]
  rw [←sum_filter,outside]
  simp [Fintype.card_prod,mul_assoc]

/-- For m+1 clusters of 2(p+1) vertices the regularity is
1+2m(p+1) and the doubled triangle deficit is (r−1)2p. -/
theorem cocktail_first_offset (m p : ℕ) (hm : 0<m) (hp : 0<p) :
    let r := m*((p+1)*2)+1
    let δ := m*((p+1)*2)*p
    IsTriangleRegular (cocktailComplement (m+1) (p+1)) r (r.choose 2-δ) := by
  let G := cocktailComplement (m+1) (p+1)
  let r := m*((p+1)*2)+1
  let δ := m*((p+1)*2)*p
  have deg (v : CocktailVertex (m+1) (p+1)) : G.degree v=r := by
    have eq := card_closedRow G v
    rw [cocktailRow,card_sdiff_of_subset (subset_univ _),cocktailHoleCard,card_univ] at eq
    simp only [CocktailVertex,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool,Nat.add_sub_cancel] at eq
    dsimp only [r]
    rw [Nat.add_mul,one_mul] at eq
    omega
  refine ⟨deg,?_⟩
  intro v
  have count := closedRow_loss G r deg v
  change rowLoss (closedRow G) v = 2*(r.choose 2-trianglesAt G v) at count
  rw [cocktailRowLoss] at count
  simp only [Nat.add_sub_cancel] at count
  have pos : 0 < δ := Nat.mul_pos (Nat.mul_pos hm (by positivity)) hp
  have twice : 2*δ=m*((p+1)*2)*(p*2) := by dsimp only [δ]; ring
  change trianglesAt G v = r.choose 2-δ
  omega

end TriangleRegular.FirstOffset
