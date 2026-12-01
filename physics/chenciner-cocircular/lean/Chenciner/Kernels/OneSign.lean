/-
Blueprint §C, items C13 and C10: consequences of the one-sign-change lemma (C8) applied with
`v(s) = w(s)/s` and `ψ(s) = s (p_A(s) - c p_B(s)) E(s)`:

* C13: `A(t) ≥ c(b) B(t)` for `t ≥ b` (paper (22));
* C10: `f_L` is nonnegative, nonincreasing and convex on `[1, ∞)` (paper, Section 6).
-/
import Chenciner.Kernels.Shape
import Chenciner.Kernels.SignChange
import Chenciner.Kernels.NegDf

open MeasureTheory Set

namespace Chenciner.Kernels

/-- Once `p_A - c p_B` is negative it stays nonpositive (from C3). -/
theorem sign_pattern (c : ℝ) {s s' : ℝ} (hs : 0 < s) (hss : s ≤ s')
    (h : pA s - c * pB s < 0) : pA s' - c * pB s' ≤ 0 := by
  have hs' := lt_of_lt_of_le hs hss
  have h1 := pA_mul_pB_antitone hs hss
  have hB := pB_pos hs
  have hB' := pB_pos hs'
  have h2 : (pA s - c * pB s) * pB s' ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg h.le hB'.le
  have h3 : (pA s' - c * pB s') * pB s ≤ 0 := by nlinarith
  by_contra hcon
  have := mul_pos (not_le.mp hcon) hB
  linarith

/-- The one-sign-change lemma for the weight `w(s)/s` and the density `s (p_A - c p_B) E`. -/
theorem key_sign {L : ℝ} (hL : 0 < L) (c : ℝ) {E : ℝ → ℝ} (hE0 : ∀ s, 0 < s → 0 ≤ E s)
    (hI1 : IntegrableOn (fun s => s * (pA s - c * pB s) * E s) (Ioi 0))
    (hI2 : IntegrableOn (fun s => wL L s * (pA s - c * pB s) * E s) (Ioi 0))
    (hint : 0 ≤ ∫ s in Ioi 0, s * (pA s - c * pB s) * E s) :
    0 ≤ ∫ s in Ioi 0, wL L s * (pA s - c * pB s) * E s := by
  have hcongr : EqOn (fun s => wL L s / s * (s * (pA s - c * pB s) * E s))
      (fun s => wL L s * (pA s - c * pB s) * E s) (Ioi 0) := fun s hs => by
    have : s ≠ 0 := ne_of_gt hs
    simp only; field_simp
  have hsign : ∀ s s', 0 < s → s ≤ s' → s * (pA s - c * pB s) * E s < 0 →
      s' * (pA s' - c * pB s') * E s' ≤ 0 := by
    intro s s' hs hss hneg
    have hs' := lt_of_lt_of_le hs hss
    have hp : pA s - c * pB s < 0 := by
      by_contra hcon
      have := mul_nonneg (mul_nonneg hs.le (not_lt.mp hcon)) (hE0 s hs)
      linarith
    exact mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos hs'.le (sign_pattern c hs hss hp)) (hE0 s' hs')
  have h := one_sign_change (ψ := fun s => s * (pA s - c * pB s) * E s)
    (v := fun s => wL L s / s)
    (fun x hx y _ hxy => wL_div_antitone hL hx hxy)
    (fun s hs => div_nonneg (wL_bounds hL hs).1.le hs.le)
    hsign hI1 ((integrableOn_congr_fun hcongr measurableSet_Ioi).mpr hI2) hint
  rwa [setIntegral_congr_fun measurableSet_Ioi hcongr] at h

/-- **C13.** `A(t) ≥ c(b) B(t)` for `t ≥ b` (paper (22); Chebyshev's inequality there, C8 here). -/
theorem cfun_mul_BK_le_AK {L b t : ℝ} (hL : 0 < L) (hb : 0 < b) (hbt : b ≤ t) :
    cfun b * BK L t ≤ AK L t := by
  have ht : 0 < t := lt_of_lt_of_le hb hbt
  have g1 : Good (fun s => s * (pA s - cfun b * pB s)) :=
    good_id.mul (good_pA.sub (good_pB.const_mul _))
  have g2 : Good (fun s => wL L s * (pA s - cfun b * pB s)) :=
    (good_wL L).mul (good_pA.sub (good_pB.const_mul _))
  have hint : 0 ≤ laplace (fun s => s * (pA s - cfun b * pB s)) t := by
    have e : laplace (fun s => s * (pA s - cfun b * pB s)) t
        = laplace (fun s => s * pA s - cfun b * (s * pB s)) t :=
      laplace_congr (fun s _ => by ring) t
    rw [e, laplace_sub (good_id.mul good_pA) ((good_id.mul good_pB).const_mul _) ht,
      laplace_const_mul, laplace_s_pA_eq_cfun ht]
    have h1 : 0 ≤ laplace (fun s => s * pB s) t :=
      laplace_nonneg (fun s hs => mul_nonneg hs.le (pB_pos hs).le) t
    have h2 := cfun_mono hb hbt
    nlinarith
  have h := key_sign hL (cfun b) (E := fun s => Real.exp (-(s * t)))
    (fun s _ => (Real.exp_pos _).le) (g1.integrable ht) (g2.integrable ht) hint
  have e2 : laplace (fun s => wL L s * (pA s - cfun b * pB s)) t = AK L t - cfun b * BK L t := by
    have e : laplace (fun s => wL L s * (pA s - cfun b * pB s)) t
        = laplace (fun s => wL L s * pA s - cfun b * (wL L s * pB s)) t :=
      laplace_congr (fun s _ => by ring) t
    rw [e, laplace_sub ((good_wL L).mul good_pA) (((good_wL L).mul good_pB).const_mul _) ht,
      laplace_const_mul]
    rfl
  have h3 : 0 ≤ AK L t - cfun b * BK L t := by rw [← e2]; exact h
  linarith

/-! ### C10 -/

/-- Integrals of a good density against a combination of three exponentials. -/
theorem integral_comb {φ : ℝ → ℝ} (hφ : Good φ) {x y z : ℝ} (hx : 0 < x) (hy : 0 < y)
    (hz : 0 < z) (a b : ℝ) :
    IntegrableOn (fun s => φ s *
        (a * Real.exp (-(s * x)) + b * Real.exp (-(s * y)) - Real.exp (-(s * z)))) (Ioi 0) ∧
      ∫ s in Ioi 0, φ s * (a * Real.exp (-(s * x)) + b * Real.exp (-(s * y)) - Real.exp (-(s * z)))
        = a * laplace φ x + b * laplace φ y - laplace φ z := by
  have ix := (hφ.integrable hx).const_mul a
  have iy := (hφ.integrable hy).const_mul b
  have iz := hφ.integrable hz
  have e : (fun s => φ s *
      (a * Real.exp (-(s * x)) + b * Real.exp (-(s * y)) - Real.exp (-(s * z))))
      = fun s => a * (φ s * Real.exp (-(s * x))) + b * (φ s * Real.exp (-(s * y)))
        - φ s * Real.exp (-(s * z)) := by
    ext s; ring
  rw [e]
  have ixy : IntegrableOn (fun s => a * (φ s * Real.exp (-(s * x)))
      + b * (φ s * Real.exp (-(s * y)))) (Ioi 0) := ix.add iy
  refine ⟨ixy.sub iz, ?_⟩
  unfold laplace
  rw [integral_sub ixy iz, integral_add ix iy, integral_const_mul, integral_const_mul]

theorem good_spf : Good (fun s => s * (pA s - 1 / 4 * pB s)) :=
  good_id.mul (good_pA.sub (good_pB.const_mul _))

theorem good_wpf (L : ℝ) : Good (fun s => wL L s * (pA s - 1 / 4 * pB s)) :=
  (good_wL L).mul (good_pA.sub (good_pB.const_mul _))

theorem laplace_spf {t : ℝ} (ht : 0 < t) :
    laplace (fun s => s * (pA s - 1 / 4 * pB s)) t = negDfInf t := by
  rw [← laplace_s_pf ht]
  exact laplace_congr (fun s _ => by ring) t

/-- Transfer of an exponential-combination inequality from `-f'` to `f_L`. -/
theorem fK_comb {L : ℝ} (hL : 0 < L) {x y z a b : ℝ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (hE : ∀ s, 0 < s →
      0 ≤ a * Real.exp (-(s * x)) + b * Real.exp (-(s * y)) - Real.exp (-(s * z)))
    (hN : 0 ≤ a * negDfInf x + b * negDfInf y - negDfInf z) :
    0 ≤ a * fK L x + b * fK L y - fK L z := by
  obtain ⟨i1, v1⟩ := integral_comb good_spf hx hy hz a b
  obtain ⟨i2, v2⟩ := integral_comb (good_wpf L) hx hy hz a b
  rw [laplace_spf hx, laplace_spf hy, laplace_spf hz] at v1
  rw [← fK_eq_laplace L hx, ← fK_eq_laplace L hy, ← fK_eq_laplace L hz] at v2
  have h := key_sign hL (1 / 4)
    (E := fun s => a * Real.exp (-(s * x)) + b * Real.exp (-(s * y)) - Real.exp (-(s * z)))
    hE i1 i2 (by rw [v1]; exact hN)
  rw [v2] at h
  exact h

/-- **C10.** `f_L` is nonnegative, nonincreasing and convex on `[1, ∞)` (paper, Section 6),
from C8 applied to `ψ(s) = s p_f(s) E(s)` with `E` a (second) difference of exponentials. -/
theorem fK_shape {L : ℝ} (hL : 0 < L) :
    ConvexOn ℝ (Ici 1) (fK L) ∧ AntitoneOn (fK L) (Ici 1) ∧ ∀ t, 1 ≤ t → 0 ≤ fK L t := by
  have hpos : ∀ y ∈ Ici (1 : ℝ), (0 : ℝ) < y := fun y hy => lt_of_lt_of_le one_pos hy
  obtain ⟨hconv, hanti⟩ := negDfInf_shape
  refine ⟨⟨convex_Ici 1, fun x hx y hy a b ha hb hab => ?_⟩, fun x hx y hy hxy => ?_,
    fun t ht => ?_⟩
  · have hz : a * x + b * y ∈ Ici (1 : ℝ) := (convex_Ici (1 : ℝ)) hx hy ha hb hab
    have hN := hconv.2 hx hy ha hb hab
    simp only [smul_eq_mul] at hN ⊢
    have h := fK_comb hL (hpos x hx) (hpos y hy) (hpos _ hz) (a := a) (b := b) (fun s _ => by
      have hc := convexOn_exp.2 (mem_univ (-(s * x))) (mem_univ (-(s * y))) ha hb hab
      simp only [smul_eq_mul] at hc
      have e : -(s * (a * x + b * y)) = a * -(s * x) + b * -(s * y) := by ring
      rw [e]; linarith) (by linarith)
    linarith
  · have hN := hanti hx hy hxy
    have h := fK_comb hL (hpos x hx) (hpos x hx) (hpos y hy) (a := 1) (b := 0) (fun s hs => by
      have : Real.exp (-(s * y)) ≤ Real.exp (-(s * x)) :=
        Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left hxy (le_of_lt hs)))
      linarith) (by linarith)
    linarith
  · have ht0 : 0 < t := lt_of_lt_of_le one_pos ht
    have h := key_sign hL (1 / 4) (E := fun s => Real.exp (-(s * t)))
      (fun s _ => (Real.exp_pos _).le) (good_spf.integrable ht0) ((good_wpf L).integrable ht0)
      (by
        have := (negDfInf_pos ht).le
        rw [← laplace_spf ht0] at this
        exact this)
    rw [fK_eq_laplace L ht0]
    exact h

end Chenciner.Kernels
