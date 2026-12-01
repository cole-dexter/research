import Mathlib

/-! # A coordinate bound from a vanishing complex power sum

If the `k`th powers cancel, each coordinate's contribution to the total
absolute `p`th power is at most half, for all integers `1 ≤ p ≤ k`.
-/

namespace WernerChargeBalance

open Finset

/-- Balance for every positive power up to the order of cancellation. -/
theorem norm_power_balance {ι : Type*} [DecidableEq ι] (s : Finset ι) (c : ι → ℂ)
    (i : ι) (hi : i ∈ s) (p k : ℕ) (hp : 0 < p) (hpk : p ≤ k)
    (cancel : ∑ j ∈ s, c j ^ k = 0) :
    ‖c i‖^p ≤ ∑ j ∈ s.erase i, ‖c j‖^p := by
  have extracted : (∑ j ∈ s.erase i, c j ^ k) = -(c i ^ k) := by
    apply eq_neg_of_add_eq_zero_left
    rwa [s.sum_erase_add _ hi]
  have triangle : ‖c i‖^k ≤ ∑ j ∈ s.erase i, ‖c j‖^k := by
    simpa only [extracted, norm_neg, norm_pow] using
      norm_sum_le (s.erase i) (fun j => c j ^ k)
  by_cases hci : c i = 0
  · simpa [hci, zero_pow hp.ne'] using
      Finset.sum_nonneg (s := s.erase i) (fun j _ => pow_nonneg (norm_nonneg (c j)) p)
  by_contra! contrary
  have small (j : ι) (hj : j ∈ s.erase i) : ‖c j‖ ≤ ‖c i‖ := by
    by_contra! bigger
    have h₁ := pow_le_pow_left₀ (norm_nonneg (c i)) bigger.le p
    have h₂ : ‖c j‖^p ≤ ∑ t ∈ s.erase i, ‖c t‖^p :=
      single_le_sum (fun t _ => pow_nonneg (norm_nonneg (c t)) p) hj
    exact (not_le_of_gt contrary) (h₁.trans h₂)
  have bound : (∑ j ∈ s.erase i, ‖c j‖^k) ≤ ‖c i‖^(k-p) * ∑ j ∈ s.erase i, ‖c j‖^p := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j hj
    calc
      ‖c j‖^k = ‖c j‖^(k-p) * ‖c j‖^p := by rw [← pow_add, Nat.sub_add_cancel hpk]
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (norm_nonneg _) (small j hj) _) (pow_nonneg (norm_nonneg _) _)
  have bad := mul_lt_mul_of_pos_left contrary (pow_pos (norm_pos_iff.mpr hci) (k-p))
  rw [← pow_add, Nat.sub_add_cancel hpk] at bad
  exact (not_lt_of_ge (triangle.trans bound)) bad

/-- The complex cubic cancellation used by the no-line charge argument. -/
theorem cube_square_balance {ι : Type*} [DecidableEq ι] (s : Finset ι) (c : ι → ℂ)
    (i : ι) (hi : i ∈ s) (cancel : ∑ j ∈ s, c j ^ 3 = 0) :
    ‖c i‖^2 ≤ ∑ j ∈ s.erase i, ‖c j‖^2 :=
  norm_power_balance s c i hi 2 3 (by decide) (by decide) cancel

end WernerChargeBalance
