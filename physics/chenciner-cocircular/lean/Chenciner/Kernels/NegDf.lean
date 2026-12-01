/-
Blueprint §C, item C11: `-f'(t) = (9t² - t - 2) / (4 t³ (t+1)³)` is nonincreasing and convex on
`[1, ∞)` (paper (29): signs of `f''`, `f'''`).
-/
import Chenciner.Kernels.Basic
import Mathlib.Analysis.Convex.Deriv

open Set

namespace Chenciner.Kernels

/-- `f''(t)`: the derivative of `-f'`, up to sign conventions `(-f')' = negDfInf'`. -/
noncomputable def negDfInf' (t : ℝ) : ℝ :=
  -(18 * t ^ 3 + 2 * t ^ 2 - 7 * t - 3) / (2 * t ^ 4 * (t + 1) ^ 4)

/-- The derivative of `negDfInf'`. -/
noncomputable def negDfInf'' (t : ℝ) : ℝ :=
  (90 * t ^ 4 + 30 * t ^ 3 - 45 * t ^ 2 - 45 * t - 12) / (2 * t ^ 5 * (t + 1) ^ 5)

theorem hasDerivAt_negDfInf {t : ℝ} (ht : 0 < t) : HasDerivAt negDfInf (negDfInf' t) t := by
  have hn : HasDerivAt (fun t : ℝ => 9 * t ^ 2 - t - 2) (18 * t - 1) t := by
    have h := ((((hasDerivAt_id' t).pow 2).const_mul 9).sub (hasDerivAt_id' t)).sub_const 2
    exact h.congr_deriv (by pi_ring)
  have hd : HasDerivAt (fun t : ℝ => 4 * t ^ 3 * (t + 1) ^ 3)
      (12 * t ^ 2 * (t + 1) ^ 3 + 12 * t ^ 3 * (t + 1) ^ 2) t := by
    have h := (((hasDerivAt_id' t).pow 3).const_mul 4).mul (((hasDerivAt_id' t).add_const 1).pow 3)
    exact h.congr_deriv (by pi_ring)
  have h := hn.div hd (by positivity)
  refine h.congr_deriv ?_
  unfold negDfInf'
  field_simp
  ring

theorem hasDerivAt_negDfInf' {t : ℝ} (ht : 0 < t) : HasDerivAt negDfInf' (negDfInf'' t) t := by
  have hn : HasDerivAt (fun t : ℝ => -(18 * t ^ 3 + 2 * t ^ 2 - 7 * t - 3))
      (-(54 * t ^ 2 + 4 * t - 7)) t := by
    have h := ((((((hasDerivAt_id' t).pow 3).const_mul 18).add
      (((hasDerivAt_id' t).pow 2).const_mul 2)).sub ((hasDerivAt_id' t).const_mul 7)).sub_const
      3).neg
    exact h.congr_deriv (by pi_ring)
  have hd : HasDerivAt (fun t : ℝ => 2 * t ^ 4 * (t + 1) ^ 4)
      (8 * t ^ 3 * (t + 1) ^ 4 + 8 * t ^ 4 * (t + 1) ^ 3) t := by
    have h := (((hasDerivAt_id' t).pow 4).const_mul 2).mul (((hasDerivAt_id' t).add_const 1).pow 4)
    exact h.congr_deriv (by pi_ring)
  have h := hn.div hd (by positivity)
  refine h.congr_deriv ?_
  unfold negDfInf''
  field_simp
  ring

theorem negDfInf'_nonpos {t : ℝ} (ht : 1 ≤ t) : negDfInf' t ≤ 0 := by
  have h0 : 0 < t := by linarith
  unfold negDfInf'
  refine div_nonpos_of_nonpos_of_nonneg ?_ (by positivity)
  nlinarith [mul_nonneg (sub_nonneg.mpr ht) h0.le, mul_nonneg (sub_nonneg.mpr ht) (sq_nonneg t)]

theorem negDfInf''_nonneg {t : ℝ} (ht : 1 ≤ t) : 0 ≤ negDfInf'' t := by
  have h0 : 0 < t := by linarith
  unfold negDfInf''
  refine div_nonneg ?_ (by positivity)
  obtain ⟨u, rfl⟩ : ∃ u, t = 1 + u := ⟨t - 1, by ring⟩
  have hu : 0 ≤ u := by linarith
  have e : 90 * (1 + u) ^ 4 + 30 * (1 + u) ^ 3 - 45 * (1 + u) ^ 2 - 45 * (1 + u) - 12
      = 18 + 315 * u + 585 * u ^ 2 + 390 * u ^ 3 + 90 * u ^ 4 := by ring
  rw [e]; positivity

/-- **C11.** Shape of `-f'` on `[1, ∞)` (paper (29): signs of `f''`, `f'''`). -/
theorem negDfInf_shape : ConvexOn ℝ (Ici 1) negDfInf ∧ AntitoneOn negDfInf (Ici 1) := by
  have hpos : ∀ y ∈ Ici (1 : ℝ), (0 : ℝ) < y := fun y hy => lt_of_lt_of_le one_pos hy
  have hcont : ContinuousOn negDfInf (Ici 1) := fun y hy =>
    (hasDerivAt_negDfInf (hpos y hy)).continuousAt.continuousWithinAt
  have hdiff : DifferentiableOn ℝ negDfInf (interior (Ici 1)) := fun y hy =>
    (hasDerivAt_negDfInf (hpos y (interior_subset hy))).differentiableAt.differentiableWithinAt
  refine ⟨?_, ?_⟩
  · refine MonotoneOn.convexOn_of_deriv (convex_Ici 1) hcont hdiff ?_
    rw [interior_Ici]
    have hmono : MonotoneOn negDfInf' (Ioi 1) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ioi 1)
        (fun y hy => (hasDerivAt_negDfInf' (lt_trans one_pos hy)).continuousAt.continuousWithinAt)
        (fun y hy => by
          rw [interior_Ioi] at hy
          exact (hasDerivAt_negDfInf'
            (lt_trans one_pos hy)).differentiableAt.differentiableWithinAt) fun y hy => ?_
      rw [interior_Ioi] at hy
      rw [(hasDerivAt_negDfInf' (lt_trans one_pos hy)).deriv]
      exact negDfInf''_nonneg (le_of_lt hy)
    intro x hx y hy hxy
    rw [(hasDerivAt_negDfInf (lt_trans one_pos hx)).deriv,
      (hasDerivAt_negDfInf (lt_trans one_pos hy)).deriv]
    exact hmono hx hy hxy
  · refine antitoneOn_of_deriv_nonpos (convex_Ici 1) hcont hdiff fun y hy => ?_
    rw [interior_Ici] at hy
    rw [(hasDerivAt_negDfInf (lt_trans one_pos hy)).deriv]
    exact negDfInf'_nonpos (le_of_lt hy)

end Chenciner.Kernels
