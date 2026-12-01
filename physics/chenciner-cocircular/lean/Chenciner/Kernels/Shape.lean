/-
Blueprint §C, item C9: the Laplace transform of a nonnegative density is nonnegative,
nonincreasing and convex on `(0, ∞)`; applications to `A`, `B`, `g_L`, `g - g_L`.
-/
import Chenciner.Kernels.Transforms
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

open MeasureTheory Set

namespace Chenciner.Kernels

/-- **C9.** The Laplace transform of a nonnegative density is nonnegative, nonincreasing and
convex on `(0, ∞)` — pointwise in `s`, no differentiation under the integral. -/
theorem laplace_shape {ψ : ℝ → ℝ} (hψ : ∀ s, 0 < s → 0 ≤ ψ s)
    (hint : ∀ t, 0 < t → IntegrableOn (fun s => ψ s * Real.exp (-(s * t))) (Ioi 0)) :
    ConvexOn ℝ (Ioi 0) (laplace ψ) ∧ AntitoneOn (laplace ψ) (Ioi 0) ∧
      ∀ t, 0 < t → 0 ≤ laplace ψ t := by
  refine ⟨⟨convex_Ioi 0, fun x hx y hy a b ha hb hab => ?_⟩, fun x hx y hy hxy => ?_,
    fun t _ => laplace_nonneg hψ t⟩
  · have hz : 0 < a * x + b * y := (convex_Ioi (0 : ℝ)) hx hy ha hb hab
    simp only [smul_eq_mul]
    unfold laplace
    rw [← integral_const_mul, ← integral_const_mul,
      ← integral_add ((hint x hx).const_mul a) ((hint y hy).const_mul b)]
    refine setIntegral_mono_on (hint _ hz) (((hint x hx).const_mul a).add ((hint y hy).const_mul b))
      measurableSet_Ioi fun s hs => ?_
    have hc := convexOn_exp.2 (mem_univ (-(s * x))) (mem_univ (-(s * y))) ha hb hab
    simp only [smul_eq_mul] at hc
    have e : -(s * (a * x + b * y)) = a * -(s * x) + b * -(s * y) := by ring
    rw [e]
    have := mul_le_mul_of_nonneg_left hc (hψ s hs)
    linarith
  · unfold laplace
    refine setIntegral_mono_on (hint y hy) (hint x hx) measurableSet_Ioi fun s hs => ?_
    exact mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left hxy (le_of_lt hs)))) (hψ s hs)

theorem Good.shape {ψ : ℝ → ℝ} (h : Good ψ) (hψ : ∀ s, 0 < s → 0 ≤ ψ s) :
    ConvexOn ℝ (Ioi 0) (laplace ψ) ∧ AntitoneOn (laplace ψ) (Ioi 0) ∧
      ∀ t, 0 < t → 0 ≤ laplace ψ t :=
  laplace_shape hψ fun _ ht => h.integrable ht

/-- Transport of "convex, antitone, nonnegative" along equality on the set. -/
theorem shape_congr {f g : ℝ → ℝ} (h : ∀ t, 0 < t → f t = g t)
    (hf : ConvexOn ℝ (Ioi 0) f ∧ AntitoneOn f (Ioi 0) ∧ ∀ t, 0 < t → 0 ≤ f t) :
    ConvexOn ℝ (Ioi 0) g ∧ AntitoneOn g (Ioi 0) ∧ ∀ t, 0 < t → 0 ≤ g t := by
  refine ⟨hf.1.congr fun t ht => h t ht, fun x hx y hy hxy => ?_, fun t ht => ?_⟩
  · rw [← h x hx, ← h y hy]; exact hf.2.1 hx hy hxy
  · rw [← h t ht]; exact hf.2.2 t ht

/-- **C9a.** -/
theorem AK_shape {L : ℝ} (hL : 0 < L) :
    ConvexOn ℝ (Ioi 0) (AK L) ∧ AntitoneOn (AK L) (Ioi 0) ∧ ∀ t, 0 < t → 0 ≤ AK L t :=
  ((good_wL L).mul good_pA).shape fun _ hs =>
    mul_nonneg (wL_bounds hL hs).1.le (pA_pos hs).le

theorem BK_shape {L : ℝ} (hL : 0 < L) :
    ConvexOn ℝ (Ioi 0) (BK L) ∧ AntitoneOn (BK L) (Ioi 0) ∧ ∀ t, 0 < t → 0 ≤ BK L t :=
  ((good_wL L).mul good_pB).shape fun _ hs =>
    mul_nonneg (wL_bounds hL hs).1.le (pB_pos hs).le

/-- `p_B - p_A/4 ≥ 0`. -/
theorem pg_nonneg {s : ℝ} (hs : 0 < s) : 0 ≤ pB s - pA s / 4 := by
  have := pA_le_pB hs.le
  have := pA_pos hs
  linarith

theorem good_pg : Good (fun s => pB s - 1 / 4 * pA s) := good_pB.sub (good_pA.const_mul _)

/-- `g_L` is the Laplace transform of `w (p_B - p_A/4)`. -/
theorem gK_eq_laplace (L : ℝ) {t : ℝ} (ht : 0 < t) :
    gK L t = laplace (fun s => wL L s * (pB s - 1 / 4 * pA s)) t := by
  have e : laplace (fun s => wL L s * (pB s - 1 / 4 * pA s)) t
      = laplace (fun s => wL L s * pB s - 1 / 4 * (wL L s * pA s)) t :=
    laplace_congr (fun s _ => by ring) t
  rw [e, laplace_sub ((good_wL L).mul good_pB) (((good_wL L).mul good_pA).const_mul _) ht,
    laplace_const_mul]
  unfold gK BK AK
  ring

/-- `f_L` is the Laplace transform of `w (p_A - p_B/4)`. -/
theorem fK_eq_laplace (L : ℝ) {t : ℝ} (ht : 0 < t) :
    fK L t = laplace (fun s => wL L s * (pA s - 1 / 4 * pB s)) t := by
  have e : laplace (fun s => wL L s * (pA s - 1 / 4 * pB s)) t
      = laplace (fun s => wL L s * pA s - 1 / 4 * (wL L s * pB s)) t :=
    laplace_congr (fun s _ => by ring) t
  rw [e, laplace_sub ((good_wL L).mul good_pA) (((good_wL L).mul good_pB).const_mul _) ht,
    laplace_const_mul]
  unfold fK BK AK
  ring

/-- `g` is the Laplace transform of `p_B - p_A/4`. -/
theorem gInf_eq_laplace {t : ℝ} (ht : 0 < t) :
    gInf t = laplace (fun s => pB s - 1 / 4 * pA s) t := by
  rw [laplace_sub good_pB (good_pA.const_mul _) ht, laplace_const_mul, laplace_pA ht,
    laplace_pB ht, gInf_eq ht]
  ring

/-- **C9b.** `g_L` has the positive density `w (p_B - p_A/4)`. -/
theorem gK_shape {L : ℝ} (hL : 0 < L) :
    ConvexOn ℝ (Ioi 0) (gK L) ∧ AntitoneOn (gK L) (Ioi 0) ∧ ∀ t, 0 < t → 0 ≤ gK L t := by
  refine shape_congr (fun t ht => (gK_eq_laplace L ht).symm)
    (((good_wL L).mul good_pg).shape fun s hs => ?_)
  have := pg_nonneg hs
  exact mul_nonneg (wL_bounds hL hs).1.le (by linarith)

/-- **C9c.** `g - g_L` has the positive density `(1 - w)(p_B - p_A/4)`. -/
theorem gInf_sub_gK_shape {L : ℝ} (hL : 0 < L) :
    ConvexOn ℝ (Ioi 0) (fun t => gInf t - gK L t) ∧
      AntitoneOn (fun t => gInf t - gK L t) (Ioi 0) ∧ ∀ t, 0 < t → 0 ≤ gInf t - gK L t := by
  have hgood : Good (fun s => (1 - wL L s) * (pB s - 1 / 4 * pA s)) :=
    ((good_const 1).sub (good_wL L)).mul good_pg
  refine shape_congr (f := laplace (fun s => (1 - wL L s) * (pB s - 1 / 4 * pA s))) (fun t ht => ?_)
    (hgood.shape fun s hs => ?_)
  · have e : laplace (fun s => (1 - wL L s) * (pB s - 1 / 4 * pA s)) t
        = laplace (fun s => (pB s - 1 / 4 * pA s) - wL L s * (pB s - 1 / 4 * pA s)) t :=
      laplace_congr (fun s _ => by ring) t
    rw [e, laplace_sub good_pg ((good_wL L).mul good_pg) ht, ← gInf_eq_laplace ht,
      ← gK_eq_laplace L ht]
  · have := pg_nonneg hs
    exact mul_nonneg (by linarith [(wL_bounds hL hs).2.1]) (by linarith)

end Chenciner.Kernels
