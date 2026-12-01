/-
Certificate that the proofs in `Chenciner/Kernels/*.lean` have exactly the statements of the
skeleton `Chenciner/Blueprint/Kernels.lean` (blueprint §C, items C2–C17): this file is a verbatim
copy of the skeleton's statements (in the namespace `Chenciner.KernelsCheck`, to avoid name
clashes with the skeleton), each closed by the corresponding theorem of `Chenciner.Kernels`.
-/
import Chenciner.Kernels.Bounds
import Chenciner.Kernels.OneSign

set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open scoped BigOperators
open MeasureTheory Set

namespace Chenciner.KernelsCheck

/-! #### Densities -/

/-- **C2.** `p_A ≤ p_B` (paper: `(p_B - p_A)' = p_A > 0`). -/
theorem pA_le_pB {s : ℝ} (hs : 0 ≤ s) : pA s ≤ pB s := by
  first | exact Kernels.pA_le_pB | (apply Kernels.pA_le_pB <;> assumption)

/-- **C3.** `p_A / p_B` is nonincreasing, in cross-multiplied form (paper (20)). -/
theorem pA_mul_pB_antitone {s s' : ℝ} (hs : 0 < s) (hss : s ≤ s') :
    pA s' * pB s ≤ pA s * pB s' := by
  first | exact Kernels.pA_mul_pB_antitone | (apply Kernels.pA_mul_pB_antitone <;> assumption)

/-- **C4a.** -/
theorem wL_bounds {L s : ℝ} (hL : 0 < L) (hs : 0 < s) :
    0 < wL L s ∧ wL L s < 1 ∧ wL L s ≤ L * s / 2 := by
  first | exact Kernels.wL_bounds | (apply Kernels.wL_bounds <;> assumption)

/-- **C4b.** `v(s) = w(s)/s` is nonincreasing (paper, Section 5). -/
theorem wL_div_antitone {L s s' : ℝ} (hL : 0 < L) (hs : 0 < s) (hss : s ≤ s') :
    wL L s' / s' ≤ wL L s / s := by
  first | exact Kernels.wL_div_antitone | (apply Kernels.wL_div_antitone <;> assumption)

/-- **C5.** Growth bounds for the densities. -/
theorem pA_pB_bounds {s : ℝ} (hs : 0 ≤ s) :
    pA s ≤ s ^ 2 / 2 ∧ pA s ≤ 1 ∧ pB s ≤ s ^ 2 / 2 ∧ pB s ≤ s := by
  first | exact Kernels.pA_pB_bounds | (apply Kernels.pA_pB_bounds <;> assumption)

/-! #### Laplace transforms -/

/-- **C6.** Integrability of a polynomially bounded density against `e^{-st}`. -/
theorem laplace_integrable {ψ : ℝ → ℝ} (hmeas : AEStronglyMeasurable ψ (volume.restrict (Ioi 0)))
    {C : ℝ} {k : ℕ} (hb : ∀ s, 0 < s → |ψ s| ≤ C * (1 + s ^ k)) {t : ℝ} (ht : 0 < t) :
    IntegrableOn (fun s => ψ s * Real.exp (-(s * t))) (Ioi 0) := by
  first | exact Kernels.laplace_integrable | (apply Kernels.laplace_integrable <;> assumption)

/-- **C7a.** `∫_0^∞ s^k e^{-st} ds = k! / t^{k+1}`. -/
theorem laplace_pow (k : ℕ) {t : ℝ} (ht : 0 < t) :
    laplace (fun s => s ^ k) t = (k.factorial : ℝ) / t ^ (k + 1) := by
  first | exact Kernels.laplace_pow | (apply Kernels.laplace_pow <;> assumption)

/-- **C7b.** (paper (28)) -/
theorem laplace_pA {t : ℝ} (ht : 0 < t) : laplace pA t = AInf t := by
  first | exact Kernels.laplace_pA | (apply Kernels.laplace_pA <;> assumption)

theorem laplace_pB {t : ℝ} (ht : 0 < t) : laplace pB t = BInf t := by
  first | exact Kernels.laplace_pB | (apply Kernels.laplace_pB <;> assumption)

/-- **C7c.** (paper, after (22)) -/
theorem laplace_s_pA {t : ℝ} (ht : 0 < t) :
    laplace (fun s => s * pA s) t = 1 / t ^ 2 - 1 / (t + 1) ^ 2 - 2 / (t + 1) ^ 3 := by
  first | exact Kernels.laplace_s_pA | (apply Kernels.laplace_s_pA <;> assumption)

theorem laplace_s_pB {t : ℝ} (ht : 0 < t) :
    laplace (fun s => s * pB s) t = 2 / t ^ 3 - 1 / t ^ 2 + 1 / (t + 1) ^ 2 := by
  first | exact Kernels.laplace_s_pB | (apply Kernels.laplace_s_pB <;> assumption)

/-- **C7d.** The ratio in (22) is `c(t)`. -/
theorem laplace_s_pA_eq_cfun {t : ℝ} (ht : 0 < t) :
    laplace (fun s => s * pA s) t = cfun t * laplace (fun s => s * pB s) t := by
  first | exact Kernels.laplace_s_pA_eq_cfun | (apply Kernels.laplace_s_pA_eq_cfun <;> assumption)

/-- **C7e.** `∫ s p_f(s) e^{-st} ds = -f'(t)` (paper (29)). -/
theorem laplace_s_pf {t : ℝ} (ht : 0 < t) :
    laplace (fun s => s * (pA s - pB s / 4)) t = negDfInf t := by
  first | exact Kernels.laplace_s_pf | (apply Kernels.laplace_s_pf <;> assumption)

/-- **C8.** *One sign change* (paper, Lemma 2), in a form that needs no explicit crossing point:
if `ψ`, once negative, stays nonpositive, `v ≥ 0` is nonincreasing and `∫ψ ≥ 0`, then
`∫ vψ ≥ 0`. -/
theorem one_sign_change {ψ v : ℝ → ℝ} (hv_anti : AntitoneOn v (Ioi 0))
    (hv_nonneg : ∀ s, 0 < s → 0 ≤ v s)
    (hsign : ∀ s s', 0 < s → s ≤ s' → ψ s < 0 → ψ s' ≤ 0)
    (hψ : IntegrableOn ψ (Ioi 0)) (hvψ : IntegrableOn (fun s => v s * ψ s) (Ioi 0))
    (hint : 0 ≤ ∫ s in Ioi 0, ψ s) : 0 ≤ ∫ s in Ioi 0, v s * ψ s := by
  first | exact Kernels.one_sign_change | (apply Kernels.one_sign_change <;> assumption)

/-- **C9.** The Laplace transform of a nonnegative density is nonnegative, nonincreasing and
convex on `(0, ∞)` — pointwise in `s`, no differentiation under the integral. -/
theorem laplace_shape {ψ : ℝ → ℝ} (hψ : ∀ s, 0 < s → 0 ≤ ψ s)
    (hint : ∀ t, 0 < t → IntegrableOn (fun s => ψ s * Real.exp (-(s * t))) (Ioi 0)) :
    ConvexOn ℝ (Ioi 0) (laplace ψ) ∧ AntitoneOn (laplace ψ) (Ioi 0) ∧
      ∀ t, 0 < t → 0 ≤ laplace ψ t := by
  first | exact Kernels.laplace_shape | (apply Kernels.laplace_shape <;> assumption)

/-- **C9a.** -/
theorem AK_shape {L : ℝ} (hL : 0 < L) :
    ConvexOn ℝ (Ioi 0) (AK L) ∧ AntitoneOn (AK L) (Ioi 0) ∧ ∀ t, 0 < t → 0 ≤ AK L t := by
  first | exact Kernels.AK_shape | (apply Kernels.AK_shape <;> assumption)

theorem BK_shape {L : ℝ} (hL : 0 < L) :
    ConvexOn ℝ (Ioi 0) (BK L) ∧ AntitoneOn (BK L) (Ioi 0) ∧ ∀ t, 0 < t → 0 ≤ BK L t := by
  first | exact Kernels.BK_shape | (apply Kernels.BK_shape <;> assumption)

/-- **C9b.** `g_L` has the positive density `w (p_B - p_A/4)`. -/
theorem gK_shape {L : ℝ} (hL : 0 < L) :
    ConvexOn ℝ (Ioi 0) (gK L) ∧ AntitoneOn (gK L) (Ioi 0) ∧ ∀ t, 0 < t → 0 ≤ gK L t := by
  first | exact Kernels.gK_shape | (apply Kernels.gK_shape <;> assumption)

/-- **C9c.** `g - g_L` has the positive density `(1 - w)(p_B - p_A/4)`. -/
theorem gInf_sub_gK_shape {L : ℝ} (hL : 0 < L) :
    ConvexOn ℝ (Ioi 0) (fun t => gInf t - gK L t) ∧
      AntitoneOn (fun t => gInf t - gK L t) (Ioi 0) ∧ ∀ t, 0 < t → 0 ≤ gInf t - gK L t := by
  first | exact Kernels.gInf_sub_gK_shape | (apply Kernels.gInf_sub_gK_shape <;> assumption)

/-- **C11.** Shape of `-f'` on `[1, ∞)` (paper (29): signs of `f''`, `f'''`). -/
theorem negDfInf_shape : ConvexOn ℝ (Ici 1) negDfInf ∧ AntitoneOn negDfInf (Ici 1) := by
  first | exact Kernels.negDfInf_shape | (apply Kernels.negDfInf_shape <;> assumption)

/-- **C10.** `f_L` is nonnegative, nonincreasing and convex on `[1, ∞)` (paper, Section 6),
from C8 applied to `ψ(s) = s p_f(s) E(s)` with `E` a (second) difference of exponentials. -/
theorem fK_shape {L : ℝ} (hL : 0 < L) :
    ConvexOn ℝ (Ici 1) (fK L) ∧ AntitoneOn (fK L) (Ici 1) ∧ ∀ t, 1 ≤ t → 0 ≤ fK L t := by
  first | exact Kernels.fK_shape | (apply Kernels.fK_shape <;> assumption)

/-- **C12.** `A ≤ B`. -/
theorem AK_le_BK {L t : ℝ} (hL : 0 < L) (ht : 0 < t) : AK L t ≤ BK L t := by
  first | exact Kernels.AK_le_BK | (apply Kernels.AK_le_BK <;> assumption)

/-- **C13.** `A(t) ≥ c(b) B(t)` for `t ≥ b` (paper (22); Chebyshev's inequality there, C8 here). -/
theorem cfun_mul_BK_le_AK {L b t : ℝ} (hL : 0 < L) (hb : 0 < b) (hbt : b ≤ t) :
    cfun b * BK L t ≤ AK L t := by
  first | exact Kernels.cfun_mul_BK_le_AK | (apply Kernels.cfun_mul_BK_le_AK <;> assumption)

/-- **C14.** Decay bounds (paper (13) and Section 6). -/
theorem kernel_bounds {L t : ℝ} (hL : 0 < L) (ht : 0 < t) :
    kK L t ≤ L / (2 * t ^ 2) ∧ UK L t ≤ 1 / t ^ 2 ∧ AK L t ≤ AInf t ∧ BK L t ≤ BInf t ∧
      0 ≤ kK L t ∧ 0 ≤ UK L t := by
  first | exact Kernels.kernel_bounds | (apply Kernels.kernel_bounds <;> assumption)

/-- **C17.** `A = C - U(·+1)`, `B = U - C` with `C(t) = k(t) - k(t+1)` (paper (12)). -/
theorem AK_eq {L t : ℝ} (hL : 0 < L) (ht : 0 < t) :
    AK L t = kK L t - kK L (t + 1) - UK L (t + 1) := by
  first | exact Kernels.AK_eq | (apply Kernels.AK_eq <;> assumption)

theorem BK_eq {L t : ℝ} (hL : 0 < L) (ht : 0 < t) :
    BK L t = UK L t - (kK L t - kK L (t + 1)) := by
  first | exact Kernels.BK_eq | (apply Kernels.BK_eq <;> assumption)

/-- **C15.** Telescoping: `∑_{j ≥ 1} (A + B)(j) = U(1)` (paper, Section 8) and
`∑ f_L(j) + ∑ g_L(j) = (3/4) U(1)` (paper (32)). -/
theorem tsum_AK_add_BK {L : ℝ} (hL : 0 < L) :
    Summable (fun j : ℕ => AK L ((j : ℝ) + 1)) ∧ Summable (fun j : ℕ => BK L ((j : ℝ) + 1)) ∧
      ∑' j : ℕ, AK L ((j : ℝ) + 1) + ∑' j : ℕ, BK L ((j : ℝ) + 1) = UK L 1 := by
  first | exact Kernels.tsum_AK_add_BK | (apply Kernels.tsum_AK_add_BK <;> assumption)

theorem tsum_fK_add_gK {L : ℝ} (hL : 0 < L) :
    ∑' j : ℕ, fK L ((j : ℝ) + 1) + ∑' j : ℕ, gK L ((j : ℝ) + 1) = 3 / 4 * UK L 1 := by
  first | exact Kernels.tsum_fK_add_gK | (apply Kernels.tsum_fK_add_gK <;> assumption)

/-- **C14b.** Summability of lattice samples. -/
theorem summable_gK {L d : ℝ} (hL : 0 < L) (hd : 0 < d) :
    Summable (fun j : ℕ => gK L (((j : ℝ) + 1) * d)) := by
  first | exact Kernels.summable_gK | (apply Kernels.summable_gK <;> assumption)

theorem summable_fK {L : ℝ} (hL : 0 < L) : Summable (fun j : ℕ => fK L ((j : ℝ) + 1)) := by
  first | exact Kernels.summable_fK | (apply Kernels.summable_fK <;> assumption)

theorem summable_gInf {d : ℝ} (hd : 0 < d) : Summable (fun j : ℕ => gInf (((j : ℝ) + 1) * d)) := by
  first | exact Kernels.summable_gInf | (apply Kernels.summable_gInf <;> assumption)

/-- **C16.** `7/9 ≤ U(1) ≤ 1` for `L ≥ 2` and `D ≥ 1` (paper (24), (35), (37)). -/
theorem UK_one_bounds {L : ℝ} (hL : 2 ≤ L) : 7 / 9 ≤ UK L 1 ∧ UK L 1 ≤ 1 := by
  first | exact Kernels.UK_one_bounds | (apply Kernels.UK_one_bounds <;> assumption)

theorem one_le_DK {L : ℝ} (hL : 0 < L) : 1 ≤ DK L := by
  first | exact Kernels.one_le_DK | (apply Kernels.one_le_DK <;> assumption)

end Chenciner.KernelsCheck


