import SevenOrder
import BoundedDisplacementObservation
import BoundedDisplacementMatching
import PackedAdjoint

-- Co-authors and owners: Cole Dexter and GPT 6.2 Astra.
namespace BoundedDisplacement

/-- Every coefficient window certified by the width-seven Padé proof consists
of the actual bounded-displacement permutation counts reduced modulo 65521. -/
theorem seven_terms_are_derangement_counts (t : ℕ) (ht : t<3560) :
    (DisplacementPolynomial.digit (t+1) Displacement.k7terms : ZMod 65521) =
      (derangementCount 7 (t+1) : ZMod 65521) := by
  have output := Displacement.seven_outputs_of_adjoint Displacement.advance_seven_canonical
    Displacement.advance_seven_adjoint (t+1) (by omega)
  have bitLane (i a : ℕ) : DisplacementPolynomial.digit i a =
      ((a >>> (64*i)) &&& (2^64-1)) := by
    rw [Nat.and_two_pow_sub_one_eq_mod,Nat.shiftRight_eq_div_pow,Nat.pow_mul]
    rfl
  rw [bitLane]
  exact output

/-- Width seven has minimal rational recurrence order 1780. A monic recurrence
of that order holds from zero, and every nontrivial eventual recurrence has
order at least 1780, for any choice of start index. -/
theorem width_seven_minimal_rational_order :
    (∃ c : ℕ → ℚ, c 1780 = 1 ∧
      RelationFrom (fun n => (derangementCount 7 n : ℚ)) c 1780 0) ∧
    (∀ (c : ℕ → ℚ) (r start : ℕ),
      RelationFrom (fun n => (derangementCount 7 n : ℚ)) c r start →
      c r ≠ 0 → 1780 ≤ r) := by
  constructor
  · have order : ((2*7).choose 7+2^7)/2 = 1780 := by decide
    simpa only [order] using derangement_upper_order 7
  · intro c r start hc hl
    exact DisplacementPolynomial.width_seven_order_from_terms seven_terms_are_derangement_counts hc hl

end BoundedDisplacement
