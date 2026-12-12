import Mathlib.Tactic

namespace PlanarTriangulation.MixedSubdivision.FuelSchedulesAndEndpoint

/-!
# Schedule and endpoint arithmetic for Paper I

The results check inequalities for the row schedules, equal-width rounding
and the outer endpoint. The geometric construction of the schedules and
the case distinctions supplying the hypotheses are in Sections 3 and 4.
-/

/-- For integers `s₀ ≥ s₁ ≥ s₂` with `s₀ + s₁ + s₂ ≥ 4`, necessarily `2 ≤ s₀`. -/
theorem int_max_ge_two {s₀ s₁ s₂ : ℤ} (h12 : s₂ ≤ s₁) (h01 : s₁ ≤ s₀)
    (hsum : 4 ≤ s₀ + s₁ + s₂) : 2 ≤ s₀ := by
  omega

/-- Farkas combination: for `s₀ ≥ s₁ ≥ s₂ ≥ 1` with `2 ≤ s₀`,
`αᵢ ≥ 1`, and `c₀, c₁, c₂ ≥ 0` with `c₀ + c₁ + c₂ ≥ 1`, the `(1, 1/2, 1/2)` combination of
tilted corner push-apart counts satisfies `2 M ≥ b_A + b_B - 4`. -/
theorem pushApartFarkasReal {s₀ s₁ s₂ α₀ α₁ α₂ c₀ c₁ c₂ M : ℝ}
    (hs₂ : 1 ≤ s₂) (hs₁₂ : s₂ ≤ s₁) (hs₀₁ : s₁ ≤ s₀) (hs₀ : 2 ≤ s₀)
    (hα₀ : 1 ≤ α₀) (hα₁ : 1 ≤ α₁) (hα₂ : 1 ≤ α₂)
    (hc₀ : 0 ≤ c₀) (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂)
    (hsum_c : 1 ≤ c₀ + c₁ + c₂)
    (hP0p : (α₀ + c₀) * s₁ + c₁ * s₂ ≤ M)
    (hP1m : c₁ * s₂ + (α₁ + c₂) * s₀ ≤ M)
    (hP2p : (α₂ + c₂) * s₀ + c₀ * s₁ ≤ M) :
    (α₀ + α₁ + α₂ + c₀ + c₁ + c₂) + (s₀ + s₁ + s₂) - 4 ≤ 2 * M := by
  have hx₀ : 0 ≤ (α₀ - 1) * (s₁ - 1) :=
    mul_nonneg (sub_nonneg.mpr hα₀) (by linarith)
  have hx₁ : 0 ≤ (α₁ - 1) * (s₀ - 2) :=
    mul_nonneg (sub_nonneg.mpr hα₁) (sub_nonneg.mpr hs₀)
  have hx₂ : 0 ≤ (α₂ - 1) * (s₀ - 2) :=
    mul_nonneg (sub_nonneg.mpr hα₂) (sub_nonneg.mpr hs₀)
  have hd₀ : 0 ≤ ((3 : ℝ) / 2 * s₁ - s₂) * c₀ :=
    mul_nonneg (by linarith) hc₀
  have hd₁ : 0 ≤ ((1 : ℝ) / 2 * s₂) * c₁ :=
    mul_nonneg (by linarith) hc₁
  have hd₂ : 0 ≤ (s₀ - s₂) * c₂ :=
    mul_nonneg (sub_nonneg.mpr (le_trans hs₁₂ hs₀₁)) hc₂
  have hrem : 0 ≤ (s₂ - 1) * (c₀ + c₁ + c₂ - 1) :=
    mul_nonneg (sub_nonneg.mpr hs₂) (sub_nonneg.mpr hsum_c)
  nlinarith

/-- Equal-width rounding subinterval minimum: at the critical point `t_* = k / d`
inside `[k/(d+1), (k+1)/(d+1)]`, the antiderivative `Φ̃(t_*)` simplifies identically to
`k (d - k) / (2 d (d + 1)) ≥ 0`. -/
theorem equalWidthSubintervalMin {d k : ℝ} (hd : 1 ≤ d) (hk0 : 0 ≤ k) (hkd : k ≤ d) :
    k * (d + 1 - k) / (2 * (d + 1) ^ 2) - k ^ 2 / (2 * d * (d + 1) ^ 2)
      = k * (d - k) / (2 * d * (d + 1)) ∧
    0 ≤ k * (d - k) / (2 * d * (d + 1)) := by
  have hd_pos : 0 < d := by linarith
  have hd1_pos : 0 < d + 1 := by linarith
  constructor
  · field_simp
    ring
  · exact div_nonneg (mul_nonneg hk0 (sub_nonneg.mpr hkd)) (by positivity)

/-- Rounding and AM–GM: `R ≥ A_H * d + (B_H / (2 * d)) * τ` and `2 * A_H * B_H ≥ s` imply `R² ≥ s * τ`. -/
theorem stieltjesEndpointSq {R A_H B_H d s τ : ℝ}
    (hA : 0 ≤ A_H) (hB : 0 ≤ B_H) (hd : 0 < d) (hτ : 0 ≤ τ)
    (hR : A_H * d + B_H * τ / (2 * d) ≤ R)
    (hAB : s ≤ 2 * A_H * B_H) :
    s * τ ≤ R ^ 2 := by
  have hlhs_nonneg : 0 ≤ A_H * d + B_H * τ / (2 * d) := by
    have h1 : 0 ≤ A_H * d := mul_nonneg hA (le_of_lt hd)
    have h2 : 0 ≤ B_H * τ / (2 * d) := div_nonneg (mul_nonneg hB hτ) (by linarith)
    linarith
  have hsq : 2 * A_H * B_H * τ ≤ (A_H * d + B_H * τ / (2 * d)) ^ 2 := by
    have hdiff : 0 ≤ (A_H * d - B_H * τ / (2 * d)) ^ 2 := sq_nonneg _
    have hident : (A_H * d + B_H * τ / (2 * d)) ^ 2 - (A_H * d - B_H * τ / (2 * d)) ^ 2
        = 2 * A_H * B_H * τ := by
      field_simp
      ring
    linarith
  have hmono : (A_H * d + B_H * τ / (2 * d)) ^ 2 ≤ R ^ 2 := by
    have hdiff_nonneg : 0 ≤ (R - (A_H * d + B_H * τ / (2 * d))) * (R + (A_H * d + B_H * τ / (2 * d))) :=
      mul_nonneg (sub_nonneg.mpr hR) (by linarith)
    nlinarith
  have hsτ : s * τ ≤ 2 * A_H * B_H * τ :=
    mul_le_mul_of_nonneg_right hAB hτ
  linarith

/-- Outer endpoint, Case 1 (`U = u₀ + u_r ≥ 2`): synchronized uniform schedule satisfies
`U * r ≥ s` and `2 * U * p_min ≥ s`. -/
theorem outerEndpointCase1 {U p_L p_R r s : ℝ}
    (hU2 : 2 ≤ U) (hpL : 1 ≤ p_L) (hpR : 1 ≤ p_R)
    (hs : s = U + p_L + p_R - 2)
    (hr2 : (p_L + p_R) / 2 ≤ r)
    (hbisect : |p_L - p_R| ≤ U) :
    s ≤ U * r ∧ s ≤ 2 * U * min p_L p_R := by
  have hUs : U ≤ s := by linarith
  constructor
  · -- Check U * r ≥ s
    have hquad : 0 ≤ (U - 2) * (s - U) + 2 * U * (r - (p_L + p_R) / 2) := by
      have t1 : 0 ≤ (U - 2) * (s - U) := mul_nonneg (by linarith) (by linarith)
      have t2 : 0 ≤ 2 * U * (r - (p_L + p_R) / 2) :=
        mul_nonneg (by linarith) (sub_nonneg.mpr hr2)
      linarith
    nlinarith
  · -- Check 2 * U * min p_L p_R ≥ s
    have hmin_ge1 : 1 ≤ min p_L p_R := le_min hpL hpR
    have h2min : p_L + p_R - U ≤ 2 * min p_L p_R := by
      rcases le_total p_L p_R with hLR | hRL
      · rw [min_eq_left hLR]
        have habs : p_R - p_L ≤ U := (abs_le.mp hbisect).1 |> fun h => by linarith [abs_sub_comm p_L p_R, (abs_le.mp hbisect).2]
        linarith
      · rw [min_eq_right hRL]
        have habs : p_L - p_R ≤ U := (abs_le.mp hbisect).2
        linarith
    rcases le_or_gt (s / 2) U with hUbig | hUsmall
    · nlinarith
    · have hconc : 0 ≤ (U - 2) * (s - 2 * U) + (2 * s - 8) := by
        have t1 : 0 ≤ (U - 2) * (s - 2 * U) := mul_nonneg (by linarith) (by linarith)
        linarith
      have hextra : 0 ≤ U * (2 * min p_L p_R - (s + 2 - 2 * U)) :=
        mul_nonneg (by linarith) (by linarith)
      nlinarith

/-- Outer endpoint, Case 2 (`u₀ = 1, u_r = 0, K = 1`): `r = s` and `2 * min(p_L, p_R) ≥ s`. -/
theorem outerEndpointCase2 {p_L p_R s : ℝ}
    (hs : p_L + p_R = s + 1) (hbisect : |p_L - p_R| ≤ 1) :
    s ≤ 2 * min p_L p_R := by
  rcases le_total p_L p_R with hLR | hRL
  · rw [min_eq_left hLR]
    have h1 := (abs_le.mp hbisect).1
    linarith
  · rw [min_eq_right hRL]
    have h2 := (abs_le.mp hbisect).2
    linarith

/-- Outer endpoint, Case 3 (Schedule 0 when `c₁ = r₁`): `2 * r₁ + c₂ ≥ s`. -/
theorem scheduleZero_c1_eq_r1 {K₁ α β pKL δK c₂ s r₁ : ℝ}
    (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (hr₁ : r₁ = K₁ + α + β)
    (hs : s = 2 * K₁ + α + β + 2 * pKL + δK - 1)
    (hbisect : |α - β - δK| ≤ 1)
    (hc₂ : c₂ = min (2 * pKL + δK - 1) (2 * pKL)) :
    s ≤ 2 * r₁ + c₂ := by
  rw [hc₂]
  have hab : δK - 1 ≤ α + β := by
    have h1 := (abs_le.mp hbisect).1
    linarith
  rcases le_total (2 * pKL + δK - 1) (2 * pKL) with h1 | h2
  · rw [min_eq_left h1]; linarith
  · rw [min_eq_right h2]; linarith

/-- Outer endpoint, Case 3 (Schedule 0 when `c₁ = a₁ ≤ b₁` and `a₂ ≤ b₂`): `2 * a₁ + c₂ ≥ s`. -/
theorem scheduleZero_sameSide {K₁ a₁ a₂ b₂ c₂ s : ℝ}
    (hK₁ : 1 ≤ K₁) (ha₁ : 2 * K₁ ≤ a₁) (ha₂b₂ : a₂ ≤ b₂)
    (hsum_a : s ≤ a₁ + a₂)
    (hc₂ : c₂ = a₂ ∨ c₂ = a₂ - 1) :
    s ≤ 2 * a₁ + c₂ := by
  rcases hc₂ with rfl | rfl <;> linarith

/-- Outer endpoint, Case 3 (Two-Phase Schedule A): Exact polynomial identity
`v² (V_A(u/v) - s) = δ v² + w (a₁ v - 2 (v - 1) w)`. -/
theorem scheduleA_exact_identity {a₁ a₂ b₂ u v w δ T₁ m₂ V_A s : ℝ}
    (hv_ne : v ≠ 0)
    (hw : w = v - u)
    (hm₂ : m₂ = u / v)
    (ha₂b₂ : b₂ = a₂ - 2 * (v - 1))
    (hs : s = a₁ + a₂ - δ)
    (hT₁ : T₁ = a₁ + m₂ * a₂)
    (hVA : V_A = T₁ * (2 - m₂) + b₂ * (1 - m₂) ^ 2) :
    v ^ 2 * (V_A - s) = δ * v ^ 2 + w * (a₁ * v - 2 * (v - 1) * w) := by
  subst hm₂ hw ha₂b₂ hs hT₁ hVA
  field_simp
  ring

/-- Outer endpoint, Case 3 (Two-Phase Schedule A): Nonnegativity of the exact polynomial
via the sum-of-squares decomposition `w v (a₁ - 2(w - δ)) + δ (v - w)² + (2 - δ) w² ≥ 0`. -/
theorem scheduleA_nonneg {a₁ v w δ : ℝ}
    (hv : 2 ≤ v) (hδ0 : 0 ≤ δ) (hδ2 : δ ≤ 2)
    (hw0 : 0 ≤ w) (hwa : 2 * (w - δ) ≤ a₁) :
    0 ≤ δ * v ^ 2 + w * (a₁ * v - 2 * (v - 1) * w) := by
  have h1 : 0 ≤ w * v * (a₁ - 2 * (w - δ)) :=
    mul_nonneg (mul_nonneg hw0 (by linarith)) (sub_nonneg.mpr hwa)
  have h2 : 0 ≤ δ * (v - w) ^ 2 := mul_nonneg hδ0 (sq_nonneg _)
  have h3 : 0 ≤ (2 - δ) * w ^ 2 := mul_nonneg (sub_nonneg.mpr hδ2) (sq_nonneg _)
  nlinarith

#print axioms pushApartFarkasReal
#print axioms int_max_ge_two
#print axioms equalWidthSubintervalMin
#print axioms stieltjesEndpointSq
#print axioms outerEndpointCase1
#print axioms outerEndpointCase2
#print axioms scheduleZero_c1_eq_r1
#print axioms scheduleZero_sameSide
#print axioms scheduleA_exact_identity
#print axioms scheduleA_nonneg

end PlanarTriangulation.MixedSubdivision.FuelSchedulesAndEndpoint
