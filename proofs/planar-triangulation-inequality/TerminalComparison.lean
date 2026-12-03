import Mathlib.Tactic

/-!
# Scalar transfers for the planar triangulation comparison

These lemmas check the copositive terminal inequality, its exact-arithmetic
rescaling, the pointwise transport inequality, the final fractional
reconstruction, and the triangle-count reformulation. Their hypotheses are
real inequalities. The geometry, filtration, finite enumeration and integration
that establish those hypotheses are separate parts of the mathematical proof.

Lean 4.33.1, Mathlib 0df444a360eaa60ab8c11dca51a86af692955474.
-/

namespace PlanarTriangulation.TerminalComparison

theorem copositive_form {a b c u f : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hu : 0 ≤ u) (hf : 0 ≤ f)
    (hc : 0 ≤ c ∨ c ^ 2 ≤ a * b) :
    0 ≤ a * u ^ 2 + 2 * c * u * f + b * f ^ 2 := by
  rcases hc with h | h
  · positivity
  · by_cases zero : a = 0
    · subst a
      have cz : c = 0 := by nlinarith [sq_nonneg c]
      subst c
      simpa using mul_nonneg hb (sq_nonneg f)
    · have pos : 0 < a := lt_of_le_of_ne ha (Ne.symm zero)
      have disc : 0 ≤ (a * b - c ^ 2) * f ^ 2 :=
        mul_nonneg (sub_nonneg.mpr h) (sq_nonneg f)
      have product : 0 ≤ a * (a * u ^ 2 + 2 * c * u * f + b * f ^ 2) := by
        nlinarith only [disc, sq_nonneg (a * u + c * f)]
      exact nonneg_of_mul_nonneg_right product pos

theorem terminal_comparison {s t₀ t₁ k X W u f : ℝ}
    (hu : 0 ≤ u) (hf : 0 ≤ f)
    (hX : s * t₀ ≤ X ^ 2) (hW : s * t₁ ≤ W ^ 2)
    (hcross : s * k ≤ X * W ∨
      (s * k - X * W) ^ 2 ≤ (X ^ 2 - s * t₀) * (W ^ 2 - s * t₁)) :
    s * (u ^ 2 * t₀ + 2 * u * f * k + f ^ 2 * t₁) ≤ (u * X + f * W) ^ 2 := by
  have h := copositive_form (c := X * W - s * k)
    (sub_nonneg.mpr hX) (sub_nonneg.mpr hW) hu hf (by
      rcases hcross with h | h
      · exact Or.inl (sub_nonneg.mpr h)
      · right
        nlinarith only [h])
  nlinarith only [h]

/-- The exact checker uses lower bounds x and w for twice the two gains. -/
theorem scaled_terminal {s t₀ t₁ k X W x w u f : ℝ}
    (hu : 0 ≤ u) (hf : 0 ≤ f) (hx : 0 ≤ x) (hw : 0 ≤ w)
    (hX : x ≤ 2 * X) (hW : w ≤ 2 * W)
    (left : 4 * s * t₀ ≤ x ^ 2) (right : 4 * s * t₁ ≤ w ^ 2)
    (middle : 4 * s * k ≤ x * w ∨
      (4 * s * k - x * w) ^ 2 ≤ (x ^ 2 - 4 * s * t₀) * (w ^ 2 - 4 * s * t₁)) :
    s * (u ^ 2 * t₀ + 2 * u * f * k + f ^ 2 * t₁) ≤ (u * X + f * W) ^ 2 := by
  have low := terminal_comparison hu hf left right middle
  have hlow : 0 ≤ u * x + f * w := by positivity
  have high : u * x + f * w ≤ 2 * (u * X + f * W) := by
    nlinarith only [mul_nonneg hu (sub_nonneg.mpr hX),
                    mul_nonneg hf (sub_nonneg.mpr hW)]
  have squares := mul_self_le_mul_self hlow high
  nlinarith only [low, squares]

/-- Along the equal-mass curve, b * y' = slope^2 * a. -/
theorem pointwise_transport {a b slope dy : ℝ} (hb : 0 < b)
    (hm : b * dy = slope ^ 2 * a) :
    2 * slope * a ≤ b + a * dy := by
  have identity := congrArg (fun z : ℝ => a * z) hm
  have h : 0 ≤ b * ((b + a * dy) - 2 * slope * a) := by
    nlinarith only [sq_nonneg (b - slope * a), identity]
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right h hb)

/-- Restore the matched residual fractions after integrating the outer gain. -/
theorem reconstruct_fraction {ρ T t outer inner X : ℝ}
    (hρ : 0 ≤ ρ)
    (hout : (1 - ρ) * Real.sqrt (T * t) ≤ outer)
    (hin : Real.sqrt ((ρ * T) * (ρ * t)) ≤ inner)
    (hX : outer + inner ≤ X) : Real.sqrt (T * t) ≤ X := by
  have factor : (ρ * T) * (ρ * t) = ρ ^ 2 * (T * t) := by ring
  rw [factor, Real.sqrt_mul (sq_nonneg ρ), Real.sqrt_sq hρ] at hin
  linarith

/-- From the mixed gain to the triangulation conjecture's square-root form. -/
theorem to_square_root {T t C : ℝ} (hT : 0 ≤ T) (ht : 0 ≤ t)
    (gain : Real.sqrt (T * t) ≤ (C - T - t) / 2) :
    Real.sqrt T + Real.sqrt t ≤ Real.sqrt C := by
  have hC : 0 ≤ C := by linarith only [gain, Real.sqrt_nonneg (T*t), hT, ht]
  rw [Real.sqrt_mul hT] at gain
  have hsq : (Real.sqrt T + Real.sqrt t)^2 ≤ (Real.sqrt C)^2 := by
    nlinarith only [gain, Real.sq_sqrt hT, Real.sq_sqrt ht, Real.sq_sqrt hC]
  nlinarith only [hsq, Real.sqrt_nonneg C, Real.sqrt_nonneg T, Real.sqrt_nonneg t]

#print axioms copositive_form
#print axioms terminal_comparison
#print axioms scaled_terminal
#print axioms pointwise_transport
#print axioms reconstruct_fraction
#print axioms to_square_root

end PlanarTriangulation.TerminalComparison
