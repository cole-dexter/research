/-
Blueprint §C, item C6 (integrability of polynomially bounded densities against `e^{-st}`),
together with the small Laplace-transform toolkit used by the other files of `Chenciner/Kernels`:
the class `Good` of continuous polynomially bounded densities and linearity / monotonicity /
shift of `laplace` on that class.
-/
import Chenciner.Defs
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

open MeasureTheory Set

namespace Chenciner.Kernels

/-- `s^k e^{-st}` is integrable on `(0, ∞)`. -/
theorem integrableOn_pow_mul_exp (k : ℕ) {t : ℝ} (ht : 0 < t) :
    IntegrableOn (fun s : ℝ => s ^ k * Real.exp (-(s * t))) (Ioi 0) := by
  have h := integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := (k : ℝ)) (b := t)
    (by have : (0 : ℝ) ≤ k := Nat.cast_nonneg k; linarith) one_pos ht
  refine (integrableOn_congr_fun (fun s _ => ?_) measurableSet_Ioi).mp h
  simp only [Real.rpow_natCast, Real.rpow_one]
  congr 2; ring

/-- **C6.** Integrability of a polynomially bounded density against `e^{-st}`. -/
theorem laplace_integrable {ψ : ℝ → ℝ} (hmeas : AEStronglyMeasurable ψ (volume.restrict (Ioi 0)))
    {C : ℝ} {k : ℕ} (hb : ∀ s, 0 < s → |ψ s| ≤ C * (1 + s ^ k)) {t : ℝ} (ht : 0 < t) :
    IntegrableOn (fun s => ψ s * Real.exp (-(s * t))) (Ioi 0) := by
  have h0 := integrableOn_pow_mul_exp 0 ht
  have hk := integrableOn_pow_mul_exp k ht
  have hg : IntegrableOn
      (fun s : ℝ => C * (s ^ 0 * Real.exp (-(s * t)) + s ^ k * Real.exp (-(s * t)))) (Ioi 0) :=
    (h0.add hk).const_mul C
  refine Integrable.mono' hg ?_ ?_
  · exact hmeas.mul (Real.continuous_exp.comp
      ((continuous_id.mul continuous_const).neg)).aestronglyMeasurable
  · refine (ae_restrict_iff' measurableSet_Ioi).mpr (Filter.Eventually.of_forall fun s hs => ?_)
    have h1 := hb s hs
    have he : 0 < Real.exp (-(s * t)) := Real.exp_pos _
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos he]
    calc |ψ s| * Real.exp (-(s * t)) ≤ C * (1 + s ^ k) * Real.exp (-(s * t)) :=
          mul_le_mul_of_nonneg_right h1 he.le
      _ = C * (s ^ 0 * Real.exp (-(s * t)) + s ^ k * Real.exp (-(s * t))) := by ring

/-! ### Continuous polynomially bounded densities -/

/-- A density is *good* if it is continuous and polynomially bounded on `(0, ∞)`. -/
def Good (ψ : ℝ → ℝ) : Prop :=
  Continuous ψ ∧ ∃ (C : ℝ) (k : ℕ), ∀ s, 0 < s → |ψ s| ≤ C * (1 + s ^ k)

theorem Good.integrable {ψ : ℝ → ℝ} (h : Good ψ) {t : ℝ} (ht : 0 < t) :
    IntegrableOn (fun s => ψ s * Real.exp (-(s * t))) (Ioi 0) := by
  obtain ⟨hc, C, k, hb⟩ := h
  exact laplace_integrable hc.aestronglyMeasurable hb ht

theorem Good.of_bound {ψ : ℝ → ℝ} (hc : Continuous ψ) (C : ℝ) (k : ℕ)
    (hb : ∀ s, 0 < s → |ψ s| ≤ C * (1 + s ^ k)) : Good ψ := ⟨hc, C, k, hb⟩

theorem C_nonneg {ψ : ℝ → ℝ} {C : ℝ} {k : ℕ} (b : ∀ s, 0 < s → |ψ s| ≤ C * (1 + s ^ k)) :
    0 ≤ C := by
  have h := b 1 one_pos
  have h2 := abs_nonneg (ψ 1)
  rw [one_pow] at h; linarith

theorem good_const (c : ℝ) : Good (fun _ => c) :=
  Good.of_bound continuous_const |c| 0 fun s _ => by
    have := abs_nonneg c; simp; linarith

theorem good_id : Good (fun s : ℝ => s) :=
  Good.of_bound continuous_id 1 1 fun s hs => by
    rw [abs_of_pos hs, pow_one]; linarith

theorem Good.add {ψ φ : ℝ → ℝ} (h1 : Good ψ) (h2 : Good φ) : Good (fun s => ψ s + φ s) := by
  obtain ⟨c1, C1, k1, b1⟩ := h1
  obtain ⟨c2, C2, k2, b2⟩ := h2
  have hC1 : 0 ≤ C1 := C_nonneg b1
  have hC2 : 0 ≤ C2 := C_nonneg b2
  refine Good.of_bound (c1.add c2) (2 * (C1 + C2)) (k1 + k2) fun s hs => ?_
  have e1 : s ^ k1 ≤ 1 + s ^ (k1 + k2) := by
    rcases le_total s 1 with h | h
    · have := pow_le_one₀ hs.le h (n := k1); have := pow_pos hs (k1 + k2); linarith
    · have := pow_le_pow_right₀ h (Nat.le_add_right k1 k2); linarith
  have e2 : s ^ k2 ≤ 1 + s ^ (k1 + k2) := by
    rcases le_total s 1 with h | h
    · have := pow_le_one₀ hs.le h (n := k2); have := pow_pos hs (k1 + k2); linarith
    · have := pow_le_pow_right₀ h (Nat.le_add_left k2 k1); linarith
  have hp := pow_pos hs (k1 + k2)
  calc |ψ s + φ s| ≤ |ψ s| + |φ s| := abs_add_le _ _
    _ ≤ C1 * (1 + s ^ k1) + C2 * (1 + s ^ k2) := add_le_add (b1 s hs) (b2 s hs)
    _ ≤ C1 * (2 * (1 + s ^ (k1 + k2))) + C2 * (2 * (1 + s ^ (k1 + k2))) :=
        add_le_add (mul_le_mul_of_nonneg_left (by linarith) hC1)
          (mul_le_mul_of_nonneg_left (by linarith) hC2)
    _ = 2 * (C1 + C2) * (1 + s ^ (k1 + k2)) := by ring

theorem Good.mul {ψ φ : ℝ → ℝ} (h1 : Good ψ) (h2 : Good φ) : Good (fun s => ψ s * φ s) := by
  obtain ⟨c1, C1, k1, b1⟩ := h1
  obtain ⟨c2, C2, k2, b2⟩ := h2
  have hC1 : 0 ≤ C1 := C_nonneg b1
  have hC2 : 0 ≤ C2 := C_nonneg b2
  refine Good.of_bound (c1.mul c2) (3 * (C1 * C2)) (k1 + k2) fun s hs => ?_
  have e1 : s ^ k1 ≤ 1 + s ^ (k1 + k2) := by
    rcases le_total s 1 with h | h
    · have := pow_le_one₀ hs.le h (n := k1); have := pow_pos hs (k1 + k2); linarith
    · have := pow_le_pow_right₀ h (Nat.le_add_right k1 k2); linarith
  have e2 : s ^ k2 ≤ 1 + s ^ (k1 + k2) := by
    rcases le_total s 1 with h | h
    · have := pow_le_one₀ hs.le h (n := k2); have := pow_pos hs (k1 + k2); linarith
    · have := pow_le_pow_right₀ h (Nat.le_add_left k2 k1); linarith
  have hp := pow_pos hs (k1 + k2)
  have hC : 0 ≤ C1 * C2 := mul_nonneg hC1 hC2
  rw [abs_mul]
  calc |ψ s| * |φ s| ≤ (C1 * (1 + s ^ k1)) * (C2 * (1 + s ^ k2)) :=
        mul_le_mul (b1 s hs) (b2 s hs) (abs_nonneg _)
          (mul_nonneg hC1 (by have := pow_pos hs k1; linarith))
    _ = C1 * C2 * (1 + s ^ k1 + s ^ k2 + s ^ (k1 + k2)) := by rw [pow_add]; ring
    _ ≤ C1 * C2 * (3 * (1 + s ^ (k1 + k2))) := mul_le_mul_of_nonneg_left (by linarith) hC
    _ = 3 * (C1 * C2) * (1 + s ^ (k1 + k2)) := by ring

theorem Good.const_mul {ψ : ℝ → ℝ} (h : Good ψ) (c : ℝ) : Good (fun s => c * ψ s) :=
  (good_const c).mul h

theorem Good.neg {ψ : ℝ → ℝ} (h : Good ψ) : Good (fun s => -ψ s) := by
  have := h.const_mul (-1)
  simpa using this

theorem Good.sub {ψ φ : ℝ → ℝ} (h1 : Good ψ) (h2 : Good φ) : Good (fun s => ψ s - φ s) := by
  have := h1.add h2.neg
  simpa [sub_eq_add_neg] using this

theorem Good.pow {ψ : ℝ → ℝ} (h : Good ψ) (n : ℕ) : Good (fun s => ψ s ^ n) := by
  induction n with
  | zero => simpa using good_const 1
  | succ n ih => simpa [pow_succ] using ih.mul h

/-- `e^{-as}` with `a ≥ 0` is good. -/
theorem good_exp {a : ℝ} (ha : 0 ≤ a) : Good (fun s : ℝ => Real.exp (-(s * a))) :=
  Good.of_bound (Real.continuous_exp.comp (continuous_id.mul continuous_const).neg) 1 0
    fun s hs => by
      rw [abs_of_pos (Real.exp_pos _)]
      have : Real.exp (-(s * a)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
      simp; linarith

/-! ### Linearity, monotonicity and shift of `laplace` on good densities -/

theorem laplace_congr {ψ φ : ℝ → ℝ} (h : ∀ s, 0 < s → ψ s = φ s) (t : ℝ) :
    laplace ψ t = laplace φ t := by
  unfold laplace
  exact setIntegral_congr_fun measurableSet_Ioi fun s hs => by rw [h s hs]

theorem laplace_add {ψ φ : ℝ → ℝ} (h1 : Good ψ) (h2 : Good φ) {t : ℝ} (ht : 0 < t) :
    laplace (fun s => ψ s + φ s) t = laplace ψ t + laplace φ t := by
  unfold laplace
  rw [← integral_add (h1.integrable ht) (h2.integrable ht)]
  congr 1; ext s; ring

theorem laplace_sub {ψ φ : ℝ → ℝ} (h1 : Good ψ) (h2 : Good φ) {t : ℝ} (ht : 0 < t) :
    laplace (fun s => ψ s - φ s) t = laplace ψ t - laplace φ t := by
  unfold laplace
  rw [← integral_sub (h1.integrable ht) (h2.integrable ht)]
  congr 1; ext s; ring

theorem laplace_const_mul (ψ : ℝ → ℝ) (c t : ℝ) :
    laplace (fun s => c * ψ s) t = c * laplace ψ t := by
  unfold laplace
  rw [← integral_const_mul]
  congr 1; ext s; ring

theorem laplace_mono {ψ φ : ℝ → ℝ} (h1 : Good ψ) (h2 : Good φ) (h : ∀ s, 0 < s → ψ s ≤ φ s)
    {t : ℝ} (ht : 0 < t) : laplace ψ t ≤ laplace φ t := by
  unfold laplace
  exact setIntegral_mono_on (h1.integrable ht) (h2.integrable ht) measurableSet_Ioi
    fun s hs => mul_le_mul_of_nonneg_right (h s hs) (Real.exp_pos _).le

theorem laplace_nonneg {ψ : ℝ → ℝ} (h : ∀ s, 0 < s → 0 ≤ ψ s) (t : ℝ) : 0 ≤ laplace ψ t := by
  unfold laplace
  exact setIntegral_nonneg measurableSet_Ioi fun s hs => mul_nonneg (h s hs) (Real.exp_pos _).le

/-- Multiplying the density by `e^{-as}` shifts the Laplace variable. -/
theorem laplace_shift (ψ : ℝ → ℝ) (a t : ℝ) :
    laplace (fun s => ψ s * Real.exp (-(s * a))) t = laplace ψ (t + a) := by
  unfold laplace
  congr 1; ext s
  rw [mul_assoc, ← Real.exp_add]; congr 2; ring

end Chenciner.Kernels
