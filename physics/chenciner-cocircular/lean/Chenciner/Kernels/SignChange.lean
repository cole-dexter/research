/-
Blueprint §C, item C8: the "one sign change" lemma (paper, Lemma 2), without an explicit
crossing point.
-/
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

open MeasureTheory Set Filter

namespace Chenciner.Kernels

/-- **C8.** *One sign change* (paper, Lemma 2), in a form that needs no explicit crossing point:
if `ψ`, once negative, stays nonpositive, `v ≥ 0` is nonincreasing and `∫ψ ≥ 0`, then
`∫ vψ ≥ 0`. -/
theorem one_sign_change {ψ v : ℝ → ℝ} (hv_anti : AntitoneOn v (Ioi 0))
    (hv_nonneg : ∀ s, 0 < s → 0 ≤ v s)
    (hsign : ∀ s s', 0 < s → s ≤ s' → ψ s < 0 → ψ s' ≤ 0)
    (hψ : IntegrableOn ψ (Ioi 0)) (hvψ : IntegrableOn (fun s => v s * ψ s) (Ioi 0))
    (hint : 0 ≤ ∫ s in Ioi 0, ψ s) : 0 ≤ ∫ s in Ioi 0, v s * ψ s := by
  by_cases hneg : ∃ s, 0 < s ∧ ψ s < 0
  swap
  · push Not at hneg
    exact setIntegral_nonneg measurableSet_Ioi fun s hs => mul_nonneg (hv_nonneg s hs) (hneg s hs)
  -- the crossing point: the infimum of the set where `ψ < 0`
  set N : Set ℝ := {s : ℝ | 0 < s ∧ ψ s < 0} with hN
  have hNne : N.Nonempty := hneg
  have hNbdd : BddBelow N := ⟨0, fun s hs => hs.1.le⟩
  set σ := sInf N with hσ
  have hσ0 : 0 ≤ σ := le_csInf hNne fun s hs => hs.1.le
  have hlt : ∀ s, 0 < s → s < σ → 0 ≤ ψ s := by
    intro s hs hsσ
    by_contra h
    exact absurd (csInf_le hNbdd (show s ∈ N from ⟨hs, not_le.mp h⟩)) (not_le.mpr hsσ)
  have hgt : ∀ s, σ < s → ψ s ≤ 0 := by
    intro s hs
    obtain ⟨s1, hs1, hs1s⟩ := exists_lt_of_csInf_lt hNne hs
    exact hsign s1 s hs1.1 hs1s.le hs1.2
  rcases hσ0.eq_or_lt with h0 | hpos
  · -- `ψ ≤ 0` on `(0, ∞)` with `∫ψ ≥ 0`: `ψ = 0` a.e.
    have hle : ∀ s ∈ Ioi (0 : ℝ), ψ s ≤ 0 := fun s hs => hgt s (by rw [← h0]; exact hs)
    have hz : ∫ s in Ioi 0, ψ s = 0 :=
      le_antisymm (setIntegral_nonpos measurableSet_Ioi hle) hint
    have hae : (fun s => -ψ s) =ᵐ[volume.restrict (Ioi 0)] 0 := by
      have h1 : 0 ≤ᵐ[volume.restrict (Ioi 0)] fun s => -ψ s :=
        (ae_restrict_iff' measurableSet_Ioi).mpr
          (Eventually.of_forall fun s hs => neg_nonneg.mpr (hle s hs))
      exact (integral_eq_zero_iff_of_nonneg_ae h1 hψ.neg).mp (by rw [integral_neg, hz, neg_zero])
    have hv0 : ∫ s in Ioi 0, v s * ψ s = 0 := by
      have : (fun s => v s * ψ s) =ᵐ[volume.restrict (Ioi 0)] fun _ => (0 : ℝ) := by
        filter_upwards [hae] with s hs
        have : ψ s = 0 := by simpa using hs
        rw [this, mul_zero]
      rw [integral_congr_ae this]; simp
    rw [hv0]
  · have hc : 0 ≤ v σ := hv_nonneg σ hpos
    have hpt : ∀ s ∈ Ioi (0 : ℝ), 0 ≤ (v s - v σ) * ψ s := by
      intro s hs
      rcases lt_trichotomy s σ with h | h | h
      · exact mul_nonneg (sub_nonneg.mpr (hv_anti hs hpos h.le)) (hlt s hs h)
      · rw [h]; simp
      · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (hv_anti hpos hs h.le)) (hgt s h)
    have h1 : 0 ≤ ∫ s in Ioi 0, (v s - v σ) * ψ s := setIntegral_nonneg measurableSet_Ioi hpt
    have h2 : ∫ s in Ioi 0, (v s - v σ) * ψ s
        = (∫ s in Ioi 0, v s * ψ s) - v σ * ∫ s in Ioi 0, ψ s := by
      rw [← integral_const_mul, ← integral_sub hvψ (hψ.const_mul _)]
      congr 1; ext s; ring
    have h3 := mul_nonneg hc hint
    linarith

end Chenciner.Kernels
