import Mathlib.Algebra.Field.ZMod
import SevenPolynomial
import BoundedDisplacementOrder

-- Co-authors and owners: Cole Dexter and GPT 6.2 Astra.
namespace DisplacementPolynomial
open Polynomial BoundedDisplacement

private instance : Fact (Nat.Prime 65521) := ⟨by
  apply Nat.prime_def_le_sqrt.mpr
  refine ⟨by decide,?_⟩
  intro m hm hm' hd
  have hroot : Nat.sqrt 65521 = 255 := by decide +kernel
  have hmi : m-2 ∈ List.range 254 := List.mem_range.mpr (by omega)
  have hcheck := List.all_eq_true.mp Displacement.prime_trial_divisions.2 (m-2) hmi
  rw [Nat.sub_add_cancel hm] at hcheck
  have hnon : Displacement.prime % m ≠ 0 := bne_iff_ne.mp hcheck
  exact hnon (Nat.mod_eq_zero_of_dvd hd)⟩

attribute [local irreducible] unpack Displacement.k7terms Displacement.p7 Displacement.q7

/-- The only remaining term-generation input is agreement of the observed
packed boundary lanes with the width-seven derangement counts modulo 65521. -/
theorem width_seven_order_from_terms
    (hterm : ∀ t < 3560, (digit (t+1) Displacement.k7terms : K) =
      (derangementCount 7 (t+1) : K))
    {c : ℕ → ℚ} {r start : ℕ}
    (hc : RelationFrom (fun n => (derangementCount 7 n : ℚ)) c r start)
    (hlast : c r ≠ 0) : 1780 ≤ r := by
  apply derangement_pade_lower_bound (K:=K) 7 (by decide) 1 1778
    (red pN) (red qN) (red sN) seven_degrees.1 seven_degrees.2 seven_coprime _ _ hc hlast
  · apply X_pow_dvd_iff.mpr
    intro i hi
    exact seven_low_coeff i (by omega)
  · intro i j
    have hi : i.val + j.val < 3560 := by have := i.isLt; have := j.isLt; omega
    rw [seven_coeff _ hi,hterm _ hi]
    congr 2
    omega

end DisplacementPolynomial
