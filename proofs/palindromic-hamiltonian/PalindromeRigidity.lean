import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Algebra.Group.Equiv.Basic

/-! Stabilizers of Hamiltonian step sequences.
Co-authors and owners: Cole Dexter and GPT 6.2 Astra. -/

namespace PalindromeHamiltonian

/-- An automorphism that fixes a Hamiltonian word fixes every element of the group,
since each element occurs as a prefix product. -/
theorem automorphism_eq_one_of_fixed_word {G : Type*} [Group G] (w : List G)
    (covers : ∀ x : G, ∃ i : ℕ, (w.take i).prod = x)
    (f : G ≃* G) (fixes : w.map f = w) : f = MulEquiv.refl G := by
  ext x
  obtain ⟨i, rfl⟩ := covers x
  change f (w.take i).prod = (w.take i).prod
  rw [map_list_prod]
  rw [List.map_take, fixes]

end PalindromeHamiltonian
