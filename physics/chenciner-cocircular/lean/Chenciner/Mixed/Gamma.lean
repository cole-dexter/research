/-
Blueprint §F, items F4–F6: convexity of `u ↦ u g(u)` (paper (34)), the chord inequality (40) on
`[7/10, 1]` for `Γ_∞(b) = b ∑_{j ≥ 1} g(jb)`, and the endpoint bound
`Γ_∞(7/10) - Γ_∞(1) < (13/9)(3/10)`.
-/
import Chenciner.Kernels.Bounds
import Mathlib.Analysis.Convex.Deriv

open scoped BigOperators
open Set

namespace Chenciner.Mix

open Chenciner.Kernels

/-- The derivative of `u ↦ u g(u)`. -/
noncomputable def ug' (u : ℝ) : ℝ := -(3 * u ^ 2 + 6 * u + 2) / (2 * u ^ 2 * (u + 1) ^ 3)

/-- The second derivative of `u ↦ u g(u)`. -/
noncomputable def ug'' (u : ℝ) : ℝ :=
  (9 * u ^ 3 + 24 * u ^ 2 + 16 * u + 4) / (2 * u ^ 3 * (u + 1) ^ 4)

theorem hasDerivAt_ug {u : ℝ} (hu : 0 < u) : HasDerivAt (fun u => u * gInf u) (ug' u) u := by
  have hn : HasDerivAt (fun t : ℝ => 3 * t + 4) 3 u := by
    have h := ((hasDerivAt_id' u).const_mul 3).add_const 4
    exact h.congr_deriv (by pi_ring)
  have hd : HasDerivAt (fun t : ℝ => 4 * t ^ 2 * (t + 1) ^ 2)
      (8 * u * (u + 1) ^ 2 + 8 * u ^ 2 * (u + 1)) u := by
    have h := (((hasDerivAt_id' u).pow 2).const_mul 4).mul (((hasDerivAt_id' u).add_const 1).pow 2)
    exact h.congr_deriv (by pi_ring)
  have hg : HasDerivAt gInf _ u := hn.div hd (by positivity)
  have h := (hasDerivAt_id' u).mul hg
  refine h.congr_deriv ?_
  unfold ug' gInf
  field_simp
  ring

theorem hasDerivAt_ug' {u : ℝ} (hu : 0 < u) : HasDerivAt ug' (ug'' u) u := by
  have hn : HasDerivAt (fun t : ℝ => -(3 * t ^ 2 + 6 * t + 2)) (-(6 * u + 6)) u := by
    have h := (((((hasDerivAt_id' u).pow 2).const_mul 3).add
      ((hasDerivAt_id' u).const_mul 6)).add_const 2).neg
    exact h.congr_deriv (by pi_ring)
  have hd : HasDerivAt (fun t : ℝ => 2 * t ^ 2 * (t + 1) ^ 3)
      (4 * u * (u + 1) ^ 3 + 6 * u ^ 2 * (u + 1) ^ 2) u := by
    have h := (((hasDerivAt_id' u).pow 2).const_mul 2).mul (((hasDerivAt_id' u).add_const 1).pow 3)
    exact h.congr_deriv (by pi_ring)
  have h := hn.div hd (by positivity)
  refine h.congr_deriv ?_
  unfold ug''
  field_simp
  ring

theorem ug''_nonneg {u : ℝ} (hu : 0 < u) : 0 ≤ ug'' u := by
  unfold ug''; positivity

/-- **F4.** `u ↦ u g(u)` is convex on `(0, ∞)` (paper (34)). -/
theorem convexOn_mul_gInf : ConvexOn ℝ (Ioi 0) (fun u => u * gInf u) := by
  have hcont : ContinuousOn (fun u => u * gInf u) (Ioi 0) := fun y hy =>
    (hasDerivAt_ug hy).continuousAt.continuousWithinAt
  have hdiff : DifferentiableOn ℝ (fun u => u * gInf u) (interior (Ioi 0)) := fun y hy =>
    (hasDerivAt_ug (interior_subset hy)).differentiableAt.differentiableWithinAt
  refine MonotoneOn.convexOn_of_deriv (convex_Ioi 0) hcont hdiff ?_
  rw [interior_Ioi]
  have hmono : MonotoneOn ug' (Ioi 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ioi 0)
      (fun y hy => (hasDerivAt_ug' hy).continuousAt.continuousWithinAt)
      (fun y hy => by
        rw [interior_Ioi] at hy
        exact (hasDerivAt_ug' hy).differentiableAt.differentiableWithinAt) fun y hy => ?_
    rw [interior_Ioi] at hy
    rw [(hasDerivAt_ug' hy).deriv]
    exact ug''_nonneg hy
  intro x hx y hy hxy
  rw [(hasDerivAt_ug hx).deriv, (hasDerivAt_ug hy).deriv]
  exact hmono hx hy hxy

theorem summable_gInf_one : Summable (fun j : ℕ => gInf ((j : ℝ) + 1)) := by
  simpa using summable_gInf one_pos

/-- **F5.** Chord inequality on `[7/10, 1]` for `Γ_∞(b) = b ∑ g(jb)` (paper (40)). -/
theorem gamma_chord {b : ℝ} (hb : 7 / 10 ≤ b) (hb1 : b ≤ 1) :
    b * ∑' j : ℕ, gInf (((j : ℝ) + 1) * b) - ∑' j : ℕ, gInf ((j : ℝ) + 1)
      ≤ (1 - b) / (3 / 10) *
        (7 / 10 * ∑' j : ℕ, gInf (((j : ℝ) + 1) * (7 / 10)) - ∑' j : ℕ, gInf ((j : ℝ) + 1)) := by
  have hb0 : 0 < b := by linarith
  set lam : ℝ := (1 - b) / (3 / 10) with hlam
  have hl0 : 0 ≤ lam := by rw [hlam]; apply div_nonneg <;> linarith
  have hl1 : 0 ≤ 1 - lam := by
    rw [hlam, sub_nonneg, div_le_one (by norm_num)]; linarith
  have hbl : b = lam * (7 / 10) + (1 - lam) * 1 := by rw [hlam]; ring
  have hterm : ∀ j : ℕ, b * gInf (((j : ℝ) + 1) * b)
      ≤ lam * (7 / 10 * gInf (((j : ℝ) + 1) * (7 / 10))) + (1 - lam) * gInf ((j : ℝ) + 1) := by
    intro j
    have ha : (0 : ℝ) < (j : ℝ) + 1 := by positivity
    have h := convexOn_mul_gInf.2 (x := ((j : ℝ) + 1) * (7 / 10)) (y := (j : ℝ) + 1)
      (by simp only [mem_Ioi]; positivity) (by simp only [mem_Ioi]; positivity) hl0 hl1 (by ring)
    simp only [smul_eq_mul] at h
    have e : lam * (((j : ℝ) + 1) * (7 / 10)) + (1 - lam) * ((j : ℝ) + 1) = ((j : ℝ) + 1) * b := by
      rw [hbl]; ring
    rw [e] at h
    have h2 : ((j : ℝ) + 1) * (b * gInf (((j : ℝ) + 1) * b))
        ≤ ((j : ℝ) + 1) * (lam * (7 / 10 * gInf (((j : ℝ) + 1) * (7 / 10)))
          + (1 - lam) * gInf ((j : ℝ) + 1)) := by
      linarith
    exact le_of_mul_le_mul_left h2 ha
  have s1 := summable_gInf hb0
  have s2 := summable_gInf (d := 7 / 10) (by norm_num)
  have s3 := summable_gInf_one
  have h := Summable.tsum_le_tsum hterm (s1.mul_left b)
    (((s2.mul_left (7 / 10)).mul_left lam).add (s3.mul_left (1 - lam)))
  rw [tsum_mul_left, ((s2.mul_left (7 / 10)).mul_left lam).tsum_add (s3.mul_left (1 - lam)),
    tsum_mul_left, tsum_mul_left, tsum_mul_left] at h
  linarith

/-- **F6.** The endpoint: `Γ_∞(7/10) - Γ_∞(1) < (13/9)(3/10)`. -/
theorem gamma_endpoint :
    7 / 10 * ∑' j : ℕ, gInf (((j : ℝ) + 1) * (7 / 10)) - ∑' j : ℕ, gInf ((j : ℝ) + 1)
      < 13 / 9 * (3 / 10) := by
  have s2 := summable_gInf (d := 7 / 10) (by norm_num)
  have s3 := summable_gInf_one
  -- lower bound for `Γ_∞(1)` by the first eight terms
  have hlow : ∑ j ∈ Finset.range 8, gInf ((j : ℝ) + 1) ≤ ∑' j : ℕ, gInf ((j : ℝ) + 1) :=
    s3.sum_le_tsum _ fun j _ => (gInf_pos (by positivity)).le
  -- upper bound for the tail of `Γ_∞(7/10)`
  have hsplit := s2.sum_add_tsum_nat_add 8
  have htail : ∑' j : ℕ, gInf ((((j + 8 : ℕ) : ℝ) + 1) * (7 / 10)) ≤ 1 / 128 / (7 / 10 : ℝ) ^ 3 := by
    refine Real.tsum_le_of_sum_range_le (fun j => (gInf_pos (by positivity)).le) fun N => ?_
    have h1 : ∑ j ∈ Finset.range N, gInf ((((j + 8 : ℕ) : ℝ) + 1) * (7 / 10))
        ≤ ∑ j ∈ Finset.range N, 1 / (7 / 10 : ℝ) ^ 3 * (1 / ((j : ℝ) + 9) ^ 3) := by
      refine Finset.sum_le_sum fun j _ => ?_
      refine (gInf_le_inv_cube (by positivity)).trans (le_of_eq ?_)
      push_cast
      rw [mul_pow]
      field_simp
      ring
    rw [← Finset.mul_sum] at h1
    have h2 := tail_cubes' N
    have h3 : 1 / (7 / 10 : ℝ) ^ 3 * ∑ i ∈ Finset.range N, 1 / ((i : ℝ) + 9) ^ 3
        ≤ 1 / (7 / 10 : ℝ) ^ 3 * (1 / 128) := mul_le_mul_of_nonneg_left h2 (by positivity)
    calc _ ≤ _ := h1
      _ ≤ _ := h3
      _ = _ := by ring
  have hE := endpoint_rational
  rw [← Finset.mul_sum] at hE
  have e : (7 / 10 : ℝ) * (1 / 128 / (7 / 10 : ℝ) ^ 3) = 1 / 128 / (7 / 10 : ℝ) ^ 2 := by norm_num
  nlinarith

end Chenciner.Mix
