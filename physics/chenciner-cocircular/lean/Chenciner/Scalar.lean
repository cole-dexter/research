/-
Elementary scalar facts used in Sections 5 and 7 of the paper: the comparison kernels
`A_∞, B_∞, f, g` (eq. (28)), the ratio bound `c(t)` (eq. (22)), the implication (25) ⇒ (26),
the tail bound for `∑ j⁻³`, and the exact rational evaluation at `b = 7/10`
(in the restructured form of BLUEPRINT.md, §F; cf. eq. (38)–(39) of the paper).
-/
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum.BigOperators

open scoped BigOperators
open Finset

namespace Chenciner

/-- `A_∞(t) = 1 / (t (t+1)²)`, the Laplace transform of `p_A` (paper (28)). -/
noncomputable def AInf (t : ℝ) : ℝ := 1 / (t * (t + 1) ^ 2)
/-- `B_∞(t) = 1 / (t² (t+1))`, the Laplace transform of `p_B` (paper (28)). -/
noncomputable def BInf (t : ℝ) : ℝ := 1 / (t ^ 2 * (t + 1))
/-- `f = A_∞ - B_∞/4` (paper (28)). -/
noncomputable def fInf (t : ℝ) : ℝ := (3 * t - 1) / (4 * t ^ 2 * (t + 1) ^ 2)
/-- `g = B_∞ - A_∞/4` (paper (28)). -/
noncomputable def gInf (t : ℝ) : ℝ := (3 * t + 4) / (4 * t ^ 2 * (t + 1) ^ 2)
/-- `c(t) = t (3t+1) / ((t+1)(3t+2))` (paper (22)). -/
noncomputable def cfun (t : ℝ) : ℝ := t * (3 * t + 1) / ((t + 1) * (3 * t + 2))
/-- `-f'(t) = (9t² - t - 2) / (4 t³ (t+1)³)` (paper (29)): the Laplace transform of `s·p_f(s)`. -/
noncomputable def negDfInf (t : ℝ) : ℝ := (9 * t ^ 2 - t - 2) / (4 * t ^ 3 * (t + 1) ^ 3)

theorem fInf_eq {t : ℝ} (ht : 0 < t) : fInf t = AInf t - BInf t / 4 := by
  unfold fInf AInf BInf; field_simp; ring

theorem gInf_eq {t : ℝ} (ht : 0 < t) : gInf t = BInf t - AInf t / 4 := by
  unfold gInf AInf BInf; field_simp; ring

/-- `f + g = (3/4) (t⁻² - (t+1)⁻²)`: the telescoping identity behind `F(1) = 0` (paper (33)). -/
theorem fInf_add_gInf {t : ℝ} (ht : 0 < t) :
    fInf t + gInf t = 3 / 4 * (1 / t ^ 2 - 1 / (t + 1) ^ 2) := by
  unfold fInf gInf; field_simp; ring

theorem gInf_pos {t : ℝ} (ht : 0 < t) : 0 < gInf t := by unfold gInf; positivity

/-- `g(t) ≤ t⁻³` (used for the tail in (38)). -/
theorem gInf_le_inv_cube {t : ℝ} (ht : 0 < t) : gInf t ≤ 1 / t ^ 3 := by
  unfold gInf
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [pow_pos ht 2, pow_pos ht 3, pow_pos ht 4, pow_pos ht 5]

/-- `-f' > 0` on `[1, ∞)` (paper (29), first numerator `6 + 17u + 9u²` at `t = 1 + u`). -/
theorem negDfInf_pos {t : ℝ} (ht : 1 ≤ t) : 0 < negDfInf t := by
  unfold negDfInf
  have h0 : 0 < t := by linarith
  have : 0 < 9 * t ^ 2 - t - 2 := by nlinarith
  positivity

theorem cfun_pos {t : ℝ} (ht : 0 < t) : 0 < cfun t := by unfold cfun; positivity

theorem cfun_lt_one {t : ℝ} (ht : 0 < t) : cfun t < 1 := by
  unfold cfun
  rw [div_lt_one (by positivity)]
  nlinarith

/-- `c` is nondecreasing on `(0, ∞)` (paper: `c' > 0`). -/
theorem cfun_mono {s t : ℝ} (hs : 0 < s) (hst : s ≤ t) : cfun s ≤ cfun t := by
  have ht : 0 < t := lt_of_lt_of_le hs hst
  unfold cfun
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have key : t * (3 * t + 1) * ((s + 1) * (3 * s + 2)) - s * (3 * s + 1) * ((t + 1) * (3 * t + 2))
      = (t - s) * (12 * s * t + 6 * s + 6 * t + 2) := by ring
  have : 0 ≤ (t - s) * (12 * s * t + 6 * s + 6 * t + 2) :=
    mul_nonneg (by linarith) (by positivity)
  linarith

/-- (25) ⇒ (26) of the paper, in non-strict form: `2b - 1 ≥ c(b)(2 - b)` forces `b > 7/10`.
(`P(b) = 9b³ + 2b² - 3b - 2 ≥ 0`, while `P < 0` on `(0, 7/10]`.) -/
theorem seven_tenths_lt {b : ℝ} (hb0 : 0 < b)
    (h : cfun b * (2 - b) ≤ 2 * b - 1) : 7 / 10 < b := by
  unfold cfun at h
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)] at h
  have hP : 0 ≤ 9 * b ^ 3 + 2 * b ^ 2 - 3 * b - 2 := by nlinarith
  by_contra hcon
  replace hcon : b ≤ 7 / 10 := not_lt.mp hcon
  nlinarith [mul_nonneg hb0.le (sub_nonneg.mpr hcon), mul_nonneg (mul_nonneg hb0.le hb0.le)
    (sub_nonneg.mpr hcon), sq_nonneg b]

/-- Telescoping bound `x⁻³ ≤ ½ ((x-1)⁻² - x⁻²)`. -/
theorem inv_cube_le_telescope {x : ℝ} (hx : 2 ≤ x) :
    1 / x ^ 3 ≤ 1 / (2 * (x - 1) ^ 2) - 1 / (2 * x ^ 2) := by
  have h0 : 0 < x := by linarith
  have h1 : 0 < x - 1 := by linarith
  have key : 1 / (2 * (x - 1) ^ 2) - 1 / (2 * x ^ 2) - 1 / x ^ 3
      = (3 * x - 2) / (2 * x ^ 3 * (x - 1) ^ 2) := by
    field_simp; ring
  have : 0 ≤ (3 * x - 2) / (2 * x ^ 3 * (x - 1) ^ 2) :=
    div_nonneg (by linarith) (by positivity)
  linarith

/-- `∑_{j = 9}^{n+8} j⁻³ ≤ 1/128` (paper: `∑_{j>8} j⁻³ ≤ ∫_8^∞ x⁻³ dx = 1/128`), proved by
telescoping instead of an integral comparison. -/
theorem tail_cubes (n : ℕ) :
    ∑ i ∈ range n, 1 / ((i : ℝ) + 9) ^ 3 ≤ 1 / 128 - 1 / (2 * ((n : ℝ) + 8) ^ 2) := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [Finset.sum_range_succ]
    have h := inv_cube_le_telescope (x := (n : ℝ) + 9)
      (by have : (0 : ℝ) ≤ n := Nat.cast_nonneg n; linarith)
    have e : (n : ℝ) + 9 - 1 = n + 8 := by ring
    rw [e] at h
    push_cast
    have e2 : (n : ℝ) + 1 + 8 = n + 9 := by ring
    rw [e2]
    linarith

theorem tail_cubes' (n : ℕ) : ∑ i ∈ range n, 1 / ((i : ℝ) + 9) ^ 3 ≤ 1 / 128 := by
  have h := tail_cubes n
  have : (0 : ℝ) ≤ 1 / (2 * ((n : ℝ) + 8) ^ 2) := by positivity
  linarith

/-- **The exact rational inequality at `β = 7/10`** (restructured form of (38)–(39)):
`E'' = β ∑_{j≤8} g(jβ) + β⁻²/128 - ∑_{j≤8} g(j) - (13/9)(1 - β) < 0`.
Its exact value is `-17505533356326139877/5640026250559297588992 ≈ -0.0031`. -/
theorem endpoint_rational :
    (∑ j ∈ range 8, (7 / 10 : ℝ) * gInf (((j : ℝ) + 1) * (7 / 10))) + 1 / 128 / (7 / 10 : ℝ) ^ 2
      - ∑ j ∈ range 8, gInf ((j : ℝ) + 1) - 13 / 9 * (1 - 7 / 10) < 0 := by
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, gInf]
  norm_num

/-- The exact rational value of the paper's own constant `E` in (38), for the record. -/
theorem paper_E_value :
    (∑ j ∈ range 8, (fInf ((j : ℝ) + 1) + (7 / 10 : ℝ) * gInf (((j : ℝ) + 1) * (7 / 10))))
      + (1 + 1 / (7 / 10 : ℝ) ^ 2) / 128 - 9 / 4 + 3 / 2 * (7 / 10)
      = -(1794985965991645696553 : ℝ) / 84600393758389463834880 := by
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, gInf, fInf]
  norm_num

/-- (39) of the paper: `E + (1 - β)/18 < 0`. -/
theorem paper_E_bound :
    -(1794985965991645696553 : ℝ) / 84600393758389463834880 + (1 - 7 / 10) / 18 < 0 := by
  norm_num

/-! ### The Laplace densities `p_A`, `p_B` -/

/-- `p_A(s) = 1 - (1+s) e^{-s}`: Laplace density of `A_∞`. -/
noncomputable def pA (s : ℝ) : ℝ := 1 - (1 + s) * Real.exp (-s)
/-- `p_B(s) = s - 1 + e^{-s}`: Laplace density of `B_∞`. -/
noncomputable def pB (s : ℝ) : ℝ := s - 1 + Real.exp (-s)

theorem pA_pos {s : ℝ} (hs : 0 < s) : 0 < pA s := by
  unfold pA
  have h1 : s + 1 < Real.exp s := Real.add_one_lt_exp hs.ne'
  have h2 : Real.exp (-s) * Real.exp s = 1 := by rw [← Real.exp_add]; simp
  have h3 : 0 < Real.exp (-s) := Real.exp_pos _
  nlinarith

theorem pB_pos {s : ℝ} (hs : 0 < s) : 0 < pB s := by
  unfold pB
  have h1 : -s + 1 < Real.exp (-s) := Real.add_one_lt_exp (neg_ne_zero.mpr hs.ne')
  linarith

end Chenciner
