/-
Authors: Cole Dexter and GPT 6.2 Astra (Codex).
Source problem: https://arxiv.org/abs/1812.04117, Conjecture 1.
Verification and scope: see the README in this directory.
-/
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Numerical conclusion for the planar four-point bound. -/
namespace FourPointArithmetic

/-- The quadratic upper envelope for the number of points in one fiber. -/
noncomputable def F (t : ℝ) : ℝ := (t^2 - 3*t + 6)/6

theorem F_add_three (t : ℝ) : F (t+3) = F t + t := by unfold F; ring

/-- Independent counts within several nonempty fibers may be aggregated. -/
theorem F_add {x y : ℝ} (hx : 3 ≤ x) (hy : 3 ≤ y) : F x + F y ≤ F (x+y) := by
  unfold F
  nlinarith [mul_le_mul hx hy (by norm_num : (0:ℝ) ≤ 3) (by linarith : 0 ≤ x)]

/-- For arguments within three, the difference of the squared estimates is exactly
    `9-(x-y)^2`. -/
theorem gap_identity (x y : ℝ) :
    (x+y-3)^2 - 12*(F x + F y - 2) = (3-(x-y))*(3+(x-y)) := by unfold F; ring

private theorem near {n i x y : ℝ} (hn : n ≤ F x) (hi : i ≤ F y)
    (hlo : -3 ≤ x-y) (hhi : x-y ≤ 3) : 12*(n+i-2) ≤ (x+y-3)^2 := by
  have hg := mul_nonneg (sub_nonneg.mpr hhi) (by linarith : 0 ≤ 3+(x-y))
  rw [← gap_identity] at hg
  linarith

/-- Cap the larger argument using `i ≤ n` or `n ≤ i+y`, so that the square-gap
    identity only has to be applied at points within distance three. -/
theorem four_arithmetic {n i x y : ℝ} (hx : 3 ≤ x) (hy : 3 ≤ y)
    (hin : i ≤ n) (hni : n ≤ i + y) (hn : 6*n ≤ x^2 - 3*x + 6)
    (hi : 6*i ≤ y^2 - 3*y + 6) : 12*(n+i-2) ≤ (x+y-3)^2 := by
  have hn' : n ≤ F x := by unfold F; linarith
  have hi' : i ≤ F y := by unfold F; linarith
  by_cases hxy : x < y
  · have capped := near hn' (hin.trans hn') (by linarith) (by linarith)
    exact capped.trans (pow_le_pow_left₀ (by linarith) (by linarith : x+x-3 ≤ x+y-3) 2)
  · by_cases hgap : x ≤ y+3
    · exact near hn' hi' (by linarith) (by linarith)
    · have hc : n ≤ F (y+3) := by rw [F_add_three]; linarith
      have capped := near hc hi' (by linarith) (by linarith)
      exact capped.trans (pow_le_pow_left₀ (by linarith) (by linarith : y+3+y-3 ≤ x+y-3) 2)

/-- Natural-number form with subtraction-free hypotheses for the two envelopes. -/
theorem four_arithmetic_nat {n i x y : ℕ} (hx : 3 ≤ x) (hy : 3 ≤ y)
    (hin : i ≤ n) (hni : n ≤ i+y) (hn : 6*n + 3*x ≤ x^2 + 6)
    (hi : 6*i + 3*y ≤ y^2 + 6) : 12*(n+i-2) ≤ (x+y-3)^2 := by
  by_cases hsmall : n+i ≤ 2
  · simp [Nat.sub_eq_zero_of_le hsmall]
  · have ha : (6:ℝ)*n + 3*x ≤ (x:ℝ)^2 + 6 := by exact_mod_cast hn
    have hb : (6:ℝ)*i + 3*y ≤ (y:ℝ)^2 + 6 := by exact_mod_cast hi
    have bound := four_arithmetic (n := (n:ℝ)) (i := (i:ℝ)) (x := (x:ℝ)) (y := (y:ℝ))
      (by exact_mod_cast hx) (by exact_mod_cast hy) (by exact_mod_cast hin) (by exact_mod_cast hni)
      (by linarith) (by linarith)
    have lhs : 2 ≤ n+i := by omega
    have rhs : 3 ≤ x+y := by omega
    exact_mod_cast (show (12:ℝ)*((n+i-2 : ℕ):ℝ) ≤ ((x+y-3 : ℕ):ℝ)^2 by
      simpa only [Nat.cast_sub lhs, Nat.cast_sub rhs, Nat.cast_add, Nat.cast_ofNat] using bound)

#print axioms four_arithmetic_nat
end FourPointArithmetic
