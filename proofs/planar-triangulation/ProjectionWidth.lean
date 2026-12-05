import Mathlib.Tactic

namespace PlanarProjectionWidth

/-- Either missing-boundary control or a lower bound on interior sums proves the result. -/
theorem equal_width_transfer (average defect boundary excess full inside result : ℝ)
    (hedge : excess ≤ defect)
    (hfull : average + min defect (boundary - 2) / 2 ≤ full)
    (hinside : average - boundary / 2 ≤ inside)
    (hcount : 2 * average + 2 * full - excess ≤ result)
    (hboth : 2 * average + 1 + full + inside ≤ result) :
    4 * average ≤ result := by
  by_cases h : defect ≤ boundary - 2
  · rw [min_eq_left h] at hfull
    linarith
  · rw [min_eq_right (le_of_not_ge h)] at hfull
    linarith

theorem one_unit_transfer (base target full inside result : ℝ)
    (hf : target ≤ full) (hi : target - 1 ≤ inside)
    (hh : base + 1 + full + inside ≤ result) : base + 2 * target ≤ result := by
  linarith

#print axioms equal_width_transfer
#print axioms one_unit_transfer
end PlanarProjectionWidth
