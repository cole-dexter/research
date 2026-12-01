import Mathlib

/-! Cole Dexter and GPT 6.2 Astra. A direct certificate at order one half. -/

namespace Zuppardo

/-- Scalar estimate for the three occupied entries of an L-shaped table. -/
theorem acuteL {x y z : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    (Real.sqrt (x^2+y^2)+z)*(Real.sqrt (x^2+z^2)+y) ≥
    (x+y+z)*Real.sqrt (x^2+y^2+z^2) := by
  set A := Real.sqrt (x^2+y^2)
  set B := Real.sqrt (x^2+z^2)
  set R := Real.sqrt (x^2+y^2+z^2)
  have a : 0 ≤ A := Real.sqrt_nonneg _
  have b : 0 ≤ B := Real.sqrt_nonneg _
  have r : 0 ≤ R := Real.sqrt_nonneg _
  have sa : A^2 = x^2+y^2 := Real.sq_sqrt (by positivity)
  have sb : B^2 = x^2+z^2 := Real.sq_sqrt (by positivity)
  have sr : R^2 = x^2+y^2+z^2 := Real.sq_sqrt (by positivity)
  have ab : x*R ≤ A*B := by
    apply (sq_le_sq₀ (mul_nonneg hx r) (mul_nonneg a b)).mp
    rw [mul_pow, mul_pow, sa, sb, sr]
    nlinarith [sq_nonneg (y*z)]
  have ar : A ≤ R := by nlinarith [sq_nonneg z]
  have br : B ≤ R := by nlinarith [sq_nonneg y]
  have arsum : y+z ≤ A+R := by
    have : y ≤ A := by nlinarith [sq_nonneg x]
    have : z ≤ R := by nlinarith [sq_nonneg y, sq_nonneg x]
    linarith
  have brsum : y+z ≤ B+R := by
    have : z ≤ B := by nlinarith [sq_nonneg x]
    have : y ≤ R := by nlinarith [sq_nonneg z, sq_nonneg x]
    linarith
  have p : (R-A)*(y+z) ≤ z^2 := by
    nlinarith [mul_le_mul_of_nonneg_left arsum (sub_nonneg.mpr ar)]
  have q : (R-B)*(y+z) ≤ y^2 := by
    nlinarith [mul_le_mul_of_nonneg_left brsum (sub_nonneg.mpr br)]
  by_cases h : y+z=0
  · have y0 : y=0 := by linarith
    have z0 : z=0 := by linarith
    simp [y0, z0] at ab ⊢
    exact ab
  · have pos : 0 < y+z := lt_of_le_of_ne (add_nonneg hy hz) (Ne.symm h)
    have key : y*(R-A)+z*(R-B) ≤ y*z := by
      apply (le_of_mul_le_mul_right ?_ pos)
      nlinarith [mul_le_mul_of_nonneg_left p hy, mul_le_mul_of_nonneg_left q hz]
    nlinarith

/-- Exact comparison for the published four-level purification with Schmidt
weights 100, 1, 1, 1, after clearing its normalization. -/
theorem four_level_violation :
    (Real.sqrt 101 + Real.sqrt 2)^2 < 13 * Real.sqrt 103 := by
  have h1 := Real.sq_sqrt (show (0:ℝ) ≤ 101 by norm_num)
  have h2 := Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)
  have h3 := Real.sq_sqrt (show (0:ℝ) ≤ 103 by norm_num)
  have h4 := Real.sqrt_nonneg (103:ℝ)
  have ub1 : Real.sqrt 101 < 10.051 := by
    nlinarith [sq_nonneg (Real.sqrt 101 - 10.051)]
  have ub2 : Real.sqrt 2 < 1.415 := by
    nlinarith [sq_nonneg (Real.sqrt 2 - 1.415)]
  have lb : 10.148 < Real.sqrt 103 := by
    by_contra! h
    nlinarith [mul_nonneg h4 (sub_nonneg.mpr h)]
  have ub := add_lt_add ub1 ub2
  have pos : 0 ≤ Real.sqrt 101 + Real.sqrt 2 :=
    add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  nlinarith [mul_nonneg pos (le_of_lt (sub_pos.mpr ub)),
    mul_nonneg (le_of_lt (sub_pos.mpr ub)) (show (0:ℝ) ≤ 11.466 by norm_num)]

end Zuppardo

#print axioms Zuppardo.acuteL
#print axioms Zuppardo.four_level_violation
