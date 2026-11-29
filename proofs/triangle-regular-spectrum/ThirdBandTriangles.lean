import FirstOffsetDouble

/-! Disjoint triangles used in the cubic triangular-prism witnesses.
Co-authors and owners: Cole Dexter and GPT 6.2 Astra. -/

namespace TriangleRegular.FirstOffset
open SimpleGraph Finset

/-- Disjoint triangles, indexed by Fin m. -/
def triangleCopies (m : ℕ) : SimpleGraph (Fin m × Fin 3) where
  Adj x y := x.1=y.1 ∧ x.2≠y.2
  symm := ⟨fun _ _ h => ⟨h.1.symm,Ne.symm h.2⟩⟩
  loopless := ⟨fun _ h => h.2 rfl⟩

instance (m : ℕ) : DecidableRel (triangleCopies m).Adj := fun _ _ =>
  inferInstanceAs (Decidable ((_ = _) ∧ (_ ≠ _)))

theorem triangleCopies_parameters (m : ℕ) : IsTriangleRegular (triangleCopies m) 2 1 := by
  let G := triangleCopies m
  have row (v : Fin m × Fin 3) : closedRow G v=({v.1} ×ˢ univ) := by
    ext w
    simp only [mem_closedRow,mem_product,mem_singleton,mem_univ,and_true]
    change w=v ∨ (v.1=w.1 ∧ v.2≠w.2) ↔ w.1=v.1
    constructor
    · rintro (rfl|⟨h,_⟩)
      · rfl
      · exact h.symm
    · intro h
      by_cases h2:w.2=v.2
      · exact Or.inl (Prod.ext h h2)
      · exact Or.inr ⟨h.symm,Ne.symm h2⟩
  have deg (v : Fin m × Fin 3) : G.degree v=2 := by
    have card := card_closedRow G v
    rw [row] at card
    simp at card
    omega
  refine ⟨deg,?_⟩
  intro v
  have zero (x : Fin m × Fin 3) (hx : x∈closedRow G v) :
      (closedRow G v\closedRow G x).card=0 := by
    rw [row] at hx
    rw [row,row,mem_singleton.mp (mem_product.mp hx).1]; simp
  have s := sum_congr rfl zero
  simp only [sum_const_zero] at s
  have cl := closedRow_missing G 2 deg v
  change (∑ x∈closedRow G v,(closedRow G v\closedRow G x).card)=2*(1-trianglesAt G v) at cl
  have up : trianglesAt G v≤1 := by
    classical
    have count := card_edgeFinset_le_card_choose_two (G:=G.induce (G.neighborFinset v : Set _))
    change trianglesAt G v≤_ at count
    have q : Fintype.card (G.neighborFinset v : Set (Fin m × Fin 3))=(G.neighborFinset v).card := Fintype.card_coe (G.neighborFinset v)
    rw [q,card_neighborFinset_eq_degree,deg] at count
    exact count
  change trianglesAt G v=1
  omega

end TriangleRegular.FirstOffset
