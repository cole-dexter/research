import FlipCore
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.BooleanAlgebra

/-! Lower density of induced closed neighborhoods in a loopless regular relation.
Co-authors and owners: Cole Dexter (@cole-dexter) and GPT 6.2 Astra. -/

namespace FlipGraph

/-- At most the number of outside vertices can be missing from the induced degree of
each neighbor. Every outgoing edge of the center is present in the closed neighborhood. -/
theorem regular_closed_density {V : Type*} [Fintype V] (B : V → V → Prop)
    (irr : ∀ x, ¬B x x) {b : ℕ} (deg : ∀ x, (neighbors B x).card = b) (v : V) :
    b*(b+1) ≤ orderedEdges B (open Classical in insert v (neighbors B v)) + b*(Fintype.card V-b-1) := by
  classical
  let N := neighbors B v
  let S := insert v N
  have hn : v ∉ N := by simpa [N] using irr v
  have hncard : N.card = b := deg v
  have hs : S.card = b + 1 := by simp [S, hn, hncard]
  have hcompl : Sᶜ.card = Fintype.card V - b - 1 := by
    rw [Finset.card_compl, hs]
    omega
  have center : (S.filter (B v)).card = b := by
    have h : S.filter (B v) = N := by
      ext y
      simp only [S, N, Finset.mem_filter, Finset.mem_insert, mem_neighbors]
      grind
    rwa [h]
  have inside (x : V) : b ≤ (S.filter (B x)).card + (Fintype.card V - b - 1) := by
    have incl : neighbors B x ⊆ S.filter (B x) ∪ Sᶜ := by
      intro y hy
      by_cases hyS : y ∈ S
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hyS, mem_neighbors.mp hy⟩)
      · exact Finset.mem_union_right _ (Finset.mem_compl.mpr hyS)
    rw [← hcompl, ← deg x]
    exact (Finset.card_le_card incl).trans (Finset.card_union_le ..)
  have all := Finset.sum_le_sum (s := N) (fun x _ => inside x)
  simp only [Finset.sum_add_distrib, Finset.sum_const, hncard, nsmul_eq_mul] at all
  change b*b ≤ (∑ x ∈ N, (S.filter (B x)).card) + b*(Fintype.card V-b-1) at all
  change b*(b+1) ≤ orderedEdges B S + _
  rw [orderedEdges, show S = insert v N from rfl, Finset.sum_insert hn]
  change b*(b+1) ≤ (S.filter (B v)).card + (∑ x ∈ N, (S.filter (B x)).card) + _
  rw [center, Nat.mul_add, Nat.mul_one]
  omega

end FlipGraph
