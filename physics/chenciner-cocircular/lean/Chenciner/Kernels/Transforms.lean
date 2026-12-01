/-
Blueprint §C, item C7: explicit Laplace transforms (paper (28), (22), (29)), and goodness
(continuity + polynomial growth) of the densities used in the paper.
-/
import Chenciner.Kernels.Integrable
import Chenciner.Kernels.Basic

open MeasureTheory Set

namespace Chenciner.Kernels

/-- **C7a.** `∫_0^∞ s^k e^{-st} ds = k! / t^{k+1}`. -/
theorem laplace_pow (k : ℕ) {t : ℝ} (ht : 0 < t) :
    laplace (fun s => s ^ k) t = (k.factorial : ℝ) / t ^ (k + 1) := by
  have h := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := (k : ℝ) + 1) (r := t)
    (by positivity) ht
  have e : laplace (fun s => s ^ k) t
      = ∫ s in Ioi (0 : ℝ), s ^ ((k : ℝ) + 1 - 1) * Real.exp (-(t * s)) := by
    unfold laplace
    refine setIntegral_congr_fun measurableSet_Ioi fun s _ => ?_
    simp only [add_sub_cancel_right, Real.rpow_natCast, mul_comm]
  rw [e, h, Real.Gamma_nat_eq_factorial]
  have e2 : (1 / t) ^ ((k : ℝ) + 1) = (1 / t) ^ (k + 1) := by
    rw [← Real.rpow_natCast]; push_cast; rfl
  rw [e2, one_div, inv_pow]
  field_simp

/-- The monomial-exponential density `s^k e^{-as}`. -/
noncomputable def mexp (k : ℕ) (a : ℝ) (s : ℝ) : ℝ := s ^ k * Real.exp (-(s * a))

theorem good_mexp (k : ℕ) {a : ℝ} (ha : 0 ≤ a) : Good (mexp k a) :=
  (good_id.pow k).mul (good_exp ha)

theorem laplace_mexp (k : ℕ) {a t : ℝ} (ha : 0 ≤ a) (ht : 0 < t) :
    laplace (mexp k a) t = (k.factorial : ℝ) / (t + a) ^ (k + 1) := by
  unfold mexp
  rw [laplace_shift, laplace_pow k (by linarith)]

/-- Laplace transform of a combination of three monomial-exponentials. -/
theorem laplace_three (c₁ c₂ c₃ : ℝ) (k₁ k₂ k₃ : ℕ) {a₁ a₂ a₃ t : ℝ} (h₁ : 0 ≤ a₁) (h₂ : 0 ≤ a₂)
    (h₃ : 0 ≤ a₃) (ht : 0 < t) :
    laplace (fun s => c₁ * mexp k₁ a₁ s + c₂ * mexp k₂ a₂ s + c₃ * mexp k₃ a₃ s) t
      = c₁ * ((k₁.factorial : ℝ) / (t + a₁) ^ (k₁ + 1))
        + c₂ * ((k₂.factorial : ℝ) / (t + a₂) ^ (k₂ + 1))
        + c₃ * ((k₃.factorial : ℝ) / (t + a₃) ^ (k₃ + 1)) := by
  have g₁ := (good_mexp k₁ h₁).const_mul c₁
  have g₂ := (good_mexp k₂ h₂).const_mul c₂
  have g₃ := (good_mexp k₃ h₃).const_mul c₃
  rw [laplace_add (g₁.add g₂) g₃ ht, laplace_add g₁ g₂ ht, laplace_const_mul, laplace_const_mul,
    laplace_const_mul, laplace_mexp k₁ h₁ ht, laplace_mexp k₂ h₂ ht, laplace_mexp k₃ h₃ ht]

/-! ### Goodness of the densities -/

theorem good_exp_neg : Good (fun s : ℝ => Real.exp (-s)) := by
  simpa using good_exp (a := 1) zero_le_one

theorem good_pA : Good pA :=
  (good_const 1).sub (((good_const 1).add good_id).mul good_exp_neg)

theorem good_pB : Good pB :=
  (good_id.sub (good_const 1)).add good_exp_neg

theorem continuous_wL (L : ℝ) : Continuous (wL L) := by
  have h : wL L = fun s => Real.sinh (L * s / 2) / Real.cosh (L * s / 2) := by
    ext s; rw [wL, Real.tanh_eq_sinh_div_cosh]
  rw [h]
  have hc : Continuous fun s : ℝ => L * s / 2 := by fun_prop
  exact (Real.continuous_sinh.comp hc).div (Real.continuous_cosh.comp hc)
    fun s => (Real.cosh_pos _).ne'

theorem good_wL (L : ℝ) : Good (wL L) :=
  Good.of_bound (continuous_wL L) 1 0 fun s _ => by
    have := (Real.abs_tanh_lt_one (L * s / 2)).le
    simp only [wL, pow_zero]; linarith

/-! ### The explicit transforms -/

/-- **C7b.** (paper (28)) -/
theorem laplace_pA {t : ℝ} (ht : 0 < t) : laplace pA t = AInf t := by
  have e : laplace pA t
      = laplace (fun s => 1 * mexp 0 0 s + (-1) * mexp 0 1 s + (-1) * mexp 1 1 s) t :=
    laplace_congr (fun s _ => by simp only [pA, mexp]; simp; ring) t
  rw [e, laplace_three _ _ _ _ _ _ le_rfl zero_le_one zero_le_one ht]
  unfold AInf
  simp only [Nat.factorial]
  field_simp
  ring

theorem laplace_pB {t : ℝ} (ht : 0 < t) : laplace pB t = BInf t := by
  have e : laplace pB t
      = laplace (fun s => 1 * mexp 1 0 s + (-1) * mexp 0 0 s + 1 * mexp 0 1 s) t :=
    laplace_congr (fun s _ => by simp only [pB, mexp]; simp; ring) t
  rw [e, laplace_three _ _ _ _ _ _ le_rfl le_rfl zero_le_one ht]
  unfold BInf
  simp only [Nat.factorial]
  field_simp
  ring

/-- **C7c.** (paper, after (22)) -/
theorem laplace_s_pA {t : ℝ} (ht : 0 < t) :
    laplace (fun s => s * pA s) t = 1 / t ^ 2 - 1 / (t + 1) ^ 2 - 2 / (t + 1) ^ 3 := by
  have e : laplace (fun s => s * pA s) t
      = laplace (fun s => 1 * mexp 1 0 s + (-1) * mexp 1 1 s + (-1) * mexp 2 1 s) t :=
    laplace_congr (fun s _ => by simp only [pA, mexp]; simp; ring) t
  rw [e, laplace_three _ _ _ _ _ _ le_rfl zero_le_one zero_le_one ht]
  simp only [Nat.factorial]
  field_simp
  ring

theorem laplace_s_pB {t : ℝ} (ht : 0 < t) :
    laplace (fun s => s * pB s) t = 2 / t ^ 3 - 1 / t ^ 2 + 1 / (t + 1) ^ 2 := by
  have e : laplace (fun s => s * pB s) t
      = laplace (fun s => 1 * mexp 2 0 s + (-1) * mexp 1 0 s + 1 * mexp 1 1 s) t :=
    laplace_congr (fun s _ => by simp only [pB, mexp]; simp; ring) t
  rw [e, laplace_three _ _ _ _ _ _ le_rfl le_rfl zero_le_one ht]
  simp only [Nat.factorial]
  field_simp
  ring

/-- **C7d.** The ratio in (22) is `c(t)`. -/
theorem laplace_s_pA_eq_cfun {t : ℝ} (ht : 0 < t) :
    laplace (fun s => s * pA s) t = cfun t * laplace (fun s => s * pB s) t := by
  rw [laplace_s_pA ht, laplace_s_pB ht]
  unfold cfun
  field_simp
  ring

/-- **C7e.** `∫ s p_f(s) e^{-st} ds = -f'(t)` (paper (29)). -/
theorem laplace_s_pf {t : ℝ} (ht : 0 < t) :
    laplace (fun s => s * (pA s - pB s / 4)) t = negDfInf t := by
  have e : laplace (fun s => s * (pA s - pB s / 4)) t
      = laplace (fun s => s * pA s - 1 / 4 * (s * pB s)) t :=
    laplace_congr (fun s _ => by ring) t
  rw [e, laplace_sub (good_id.mul good_pA) ((good_id.mul good_pB).const_mul _) ht,
    laplace_const_mul, laplace_s_pA ht, laplace_s_pB ht]
  unfold negDfInf
  field_simp
  ring

end Chenciner.Kernels
