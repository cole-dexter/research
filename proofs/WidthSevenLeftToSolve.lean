import OMAStatements.S_oeis_a259780
import BoundedDisplacementMinimalSeven

/-!
Co-authors and owners: Cole Dexter and GPT 6.2 Astra.
The upstream target was formalized by GitHub contributor pmaster.
-/
namespace LeftToSolveCompatibility

open BoundedDisplacement Finset
open OMA.S_oeis_a259780

/-- The target counts the same permutations using a filtered finite set. -/
theorem sequence_eq (n : ℕ) : sequence n = derangementCount 7 n := by
  classical
  unfold OMA.S_oeis_a259780.sequence derangementCount
  rw [Nat.card_eq_fintype_card]
  symm
  apply Fintype.card_of_subtype
  intro σ
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, IsBoundedDerangement]
  apply forall_congr'
  intro i
  apply and_congr_right
  intro _
  rcases le_total (σ i).val i.val with h | h
  · rw [Nat.dist_eq_sub_of_le h]
    omega
  · rw [Nat.dist_eq_sub_of_le_right h]
    omega

/-- Convert the zero-sum relations into the monic recurrence of the target. -/
theorem exact_official_statement :
    HasRecurrence 1780 0 ∧ ∀ order N : ℕ, HasRecurrence order N → 1780 ≤ order := by
  obtain ⟨⟨p, hp, hrec⟩, hmin⟩ := width_seven_minimal_rational_order
  constructor
  · refine ⟨fun i => -p i.val, ?_⟩
    intro n hn
    have hh := hrec n hn
    rw [Finset.sum_range_succ, hp, one_mul, Finset.sum_range] at hh
    simp only [sequence_eq, neg_mul, Finset.sum_neg_distrib]
    linarith
  · intro r N hr
    obtain ⟨q, hq⟩ := hr
    let p : ℕ → ℚ := fun i => if hi : i < r then -q ⟨i, hi⟩ else 1
    apply hmin p r N _ (by simp [p])
    intro n hn
    have hh := hq n hn
    rw [Finset.sum_range_succ, Finset.sum_range]
    simp [p, ← sequence_eq, hh, Finset.sum_neg_distrib]

/-- Check definitional equality with the exact declaration in the merged statement. -/
theorem proves_merged_target :
    type_of% @OMA.S_oeis_a259780.main :=
  exact_official_statement

end LeftToSolveCompatibility

#print axioms LeftToSolveCompatibility.proves_merged_target
