/- Blueprint §C: the Laplace kernels (paper, Sections 4–6).  Statements only. -/
import Chenciner.Defs
import Mathlib.Analysis.Convex.Function
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

open scoped BigOperators
open MeasureTheory Set

namespace Chenciner

/-! #### Densities -/

/-- **C2.** `p_A ≤ p_B` (paper: `(p_B - p_A)' = p_A > 0`). -/
theorem pA_le_pB {s : ℝ} (hs : 0 ≤ s) : pA s ≤ pB s := by
  sorry

/-- **C3.** `p_A / p_B` is nonincreasing, in cross-multiplied form (paper (20)). -/
theorem pA_mul_pB_antitone {s s' : ℝ} (hs : 0 < s) (hss : s ≤ s') :
    pA s' * pB s ≤ pA s * pB s' := by
  sorry

/-- **C4a.** -/
theorem wL_bounds {L s : ℝ} (hL : 0 < L) (hs : 0 < s) :
    0 < wL L s ∧ wL L s < 1 ∧ wL L s ≤ L * s / 2 := by
  sorry

/-- **C4b.** `v(s) = w(s)/s` is nonincreasing (paper, Section 5). -/
theorem wL_div_antitone {L s s' : ℝ} (hL : 0 < L) (hs : 0 < s) (hss : s ≤ s') :
    wL L s' / s' ≤ wL L s / s := by
  sorry

/-- **C5.** Growth bounds for the densities. -/
theorem pA_pB_bounds {s : ℝ} (hs : 0 ≤ s) :
    pA s ≤ s ^ 2 / 2 ∧ pA s ≤ 1 ∧ pB s ≤ s ^ 2 / 2 ∧ pB s ≤ s := by
  sorry

/-! #### Laplace transforms -/

/-- **C6.** Integrability of a polynomially bounded density against `e^{-st}`. -/
theorem laplace_integrable {ψ : ℝ → ℝ} (hmeas : AEStronglyMeasurable ψ (volume.restrict (Ioi 0)))
    {C : ℝ} {k : ℕ} (hb : ∀ s, 0 < s → |ψ s| ≤ C * (1 + s ^ k)) {t : ℝ} (ht : 0 < t) :
    IntegrableOn (fun s => ψ s * Real.exp (-(s * t))) (Ioi 0) := by
  sorry

/-- **C7a.** `∫_0^∞ s^k e^{-st} ds = k! / t^{k+1}`. -/
theorem laplace_pow (k : ℕ) {t : ℝ} (ht : 0 < t) :
    laplace (fun s => s ^ k) t = (k.factorial : ℝ) / t ^ (k + 1) := by
  sorry

/-- **C7b.** (paper (28)) -/
theorem laplace_pA {t : ℝ} (ht : 0 < t) : laplace pA t = AInf t := by
  sorry

theorem laplace_pB {t : ℝ} (ht : 0 < t) : laplace pB t = BInf t := by
  sorry

/-- **C7c.** (paper, after (22)) -/
theorem laplace_s_pA {t : ℝ} (ht : 0 < t) :
    laplace (fun s => s * pA s) t = 1 / t ^ 2 - 1 / (t + 1) ^ 2 - 2 / (t + 1) ^ 3 := by
  sorry

theorem laplace_s_pB {t : ℝ} (ht : 0 < t) :
    laplace (fun s => s * pB s) t = 2 / t ^ 3 - 1 / t ^ 2 + 1 / (t + 1) ^ 2 := by
  sorry

/-- **C7d.** The ratio in (22) is `c(t)`. -/
theorem laplace_s_pA_eq_cfun {t : ℝ} (ht : 0 < t) :
    laplace (fun s => s * pA s) t = cfun t * laplace (fun s => s * pB s) t := by
  sorry

/-- **C7e.** `∫ s p_f(s) e^{-st} ds = -f'(t)` (paper (29)). -/
theorem laplace_s_pf {t : ℝ} (ht : 0 < t) :
    laplace (fun s => s * (pA s - pB s / 4)) t = negDfInf t := by
  sorry

/-- **C8.** *One sign change* (paper, Lemma 2), in a form that needs no explicit crossing point:
if `ψ`, once negative, stays nonpositive, `v ≥ 0` is nonincreasing and `∫ψ ≥ 0`, then
`∫ vψ ≥ 0`. -/
theorem one_sign_change {ψ v : ℝ → ℝ} (hv_anti : AntitoneOn v (Ioi 0))
    (hv_nonneg : ∀ s, 0 < s → 0 ≤ v s)
    (hsign : ∀ s s', 0 < s → s ≤ s' → ψ s < 0 → ψ s' ≤ 0)
    (hψ : IntegrableOn ψ (Ioi 0)) (hvψ : IntegrableOn (fun s => v s * ψ s) (Ioi 0))
    (hint : 0 ≤ ∫ s in Ioi 0, ψ s) : 0 ≤ ∫ s in Ioi 0, v s * ψ s := by
  sorry

/-- **C9.** The Laplace transform of a nonnegative density is nonnegative, nonincreasing and
convex on `(0, ∞)` — pointwise in `s`, no differentiation under the integral. -/
theorem laplace_shape {ψ : ℝ → ℝ} (hψ : ∀ s, 0 < s → 0 ≤ ψ s)
    (hint : ∀ t, 0 < t → IntegrableOn (fun s => ψ s * Real.exp (-(s * t))) (Ioi 0)) :
    ConvexOn ℝ (Ioi 0) (laplace ψ) ∧ AntitoneOn (laplace ψ) (Ioi 0) ∧
      ∀ t, 0 < t → 0 ≤ laplace ψ t := by
  sorry

/-- **C9a.** -/
theorem AK_shape {L : ℝ} (hL : 0 < L) :
    ConvexOn ℝ (Ioi 0) (AK L) ∧ AntitoneOn (AK L) (Ioi 0) ∧ ∀ t, 0 < t → 0 ≤ AK L t := by
  sorry

theorem BK_shape {L : ℝ} (hL : 0 < L) :
    ConvexOn ℝ (Ioi 0) (BK L) ∧ AntitoneOn (BK L) (Ioi 0) ∧ ∀ t, 0 < t → 0 ≤ BK L t := by
  sorry

/-- **C9b.** `g_L` has the positive density `w (p_B - p_A/4)`. -/
theorem gK_shape {L : ℝ} (hL : 0 < L) :
    ConvexOn ℝ (Ioi 0) (gK L) ∧ AntitoneOn (gK L) (Ioi 0) ∧ ∀ t, 0 < t → 0 ≤ gK L t := by
  sorry

/-- **C9c.** `g - g_L` has the positive density `(1 - w)(p_B - p_A/4)`. -/
theorem gInf_sub_gK_shape {L : ℝ} (hL : 0 < L) :
    ConvexOn ℝ (Ioi 0) (fun t => gInf t - gK L t) ∧
      AntitoneOn (fun t => gInf t - gK L t) (Ioi 0) ∧ ∀ t, 0 < t → 0 ≤ gInf t - gK L t := by
  sorry

/-- **C11.** Shape of `-f'` on `[1, ∞)` (paper (29): signs of `f''`, `f'''`). -/
theorem negDfInf_shape : ConvexOn ℝ (Ici 1) negDfInf ∧ AntitoneOn negDfInf (Ici 1) := by
  sorry

/-- **C10.** `f_L` is nonnegative, nonincreasing and convex on `[1, ∞)` (paper, Section 6),
from C8 applied to `ψ(s) = s p_f(s) E(s)` with `E` a (second) difference of exponentials. -/
theorem fK_shape {L : ℝ} (hL : 0 < L) :
    ConvexOn ℝ (Ici 1) (fK L) ∧ AntitoneOn (fK L) (Ici 1) ∧ ∀ t, 1 ≤ t → 0 ≤ fK L t := by
  sorry

/-- **C12.** `A ≤ B`. -/
theorem AK_le_BK {L t : ℝ} (hL : 0 < L) (ht : 0 < t) : AK L t ≤ BK L t := by
  sorry

/-- **C13.** `A(t) ≥ c(b) B(t)` for `t ≥ b` (paper (22); Chebyshev's inequality there, C8 here). -/
theorem cfun_mul_BK_le_AK {L b t : ℝ} (hL : 0 < L) (hb : 0 < b) (hbt : b ≤ t) :
    cfun b * BK L t ≤ AK L t := by
  sorry

/-- **C14.** Decay bounds (paper (13) and Section 6). -/
theorem kernel_bounds {L t : ℝ} (hL : 0 < L) (ht : 0 < t) :
    kK L t ≤ L / (2 * t ^ 2) ∧ UK L t ≤ 1 / t ^ 2 ∧ AK L t ≤ AInf t ∧ BK L t ≤ BInf t ∧
      0 ≤ kK L t ∧ 0 ≤ UK L t := by
  sorry

/-- **C17.** `A = C - U(·+1)`, `B = U - C` with `C(t) = k(t) - k(t+1)` (paper (12)). -/
theorem AK_eq {L t : ℝ} (hL : 0 < L) (ht : 0 < t) :
    AK L t = kK L t - kK L (t + 1) - UK L (t + 1) := by
  sorry

theorem BK_eq {L t : ℝ} (hL : 0 < L) (ht : 0 < t) :
    BK L t = UK L t - (kK L t - kK L (t + 1)) := by
  sorry

/-- **C15.** Telescoping: `∑_{j ≥ 1} (A + B)(j) = U(1)` (paper, Section 8) and
`∑ f_L(j) + ∑ g_L(j) = (3/4) U(1)` (paper (32)). -/
theorem tsum_AK_add_BK {L : ℝ} (hL : 0 < L) :
    Summable (fun j : ℕ => AK L ((j : ℝ) + 1)) ∧ Summable (fun j : ℕ => BK L ((j : ℝ) + 1)) ∧
      ∑' j : ℕ, AK L ((j : ℝ) + 1) + ∑' j : ℕ, BK L ((j : ℝ) + 1) = UK L 1 := by
  sorry

theorem tsum_fK_add_gK {L : ℝ} (hL : 0 < L) :
    ∑' j : ℕ, fK L ((j : ℝ) + 1) + ∑' j : ℕ, gK L ((j : ℝ) + 1) = 3 / 4 * UK L 1 := by
  sorry

/-- **C14b.** Summability of lattice samples. -/
theorem summable_gK {L d : ℝ} (hL : 0 < L) (hd : 0 < d) :
    Summable (fun j : ℕ => gK L (((j : ℝ) + 1) * d)) := by
  sorry

theorem summable_fK {L : ℝ} (hL : 0 < L) : Summable (fun j : ℕ => fK L ((j : ℝ) + 1)) := by
  sorry

theorem summable_gInf {d : ℝ} (hd : 0 < d) : Summable (fun j : ℕ => gInf (((j : ℝ) + 1) * d)) := by
  sorry

/-- **C16.** `7/9 ≤ U(1) ≤ 1` for `L ≥ 2` and `D ≥ 1` (paper (24), (35), (37)). -/
theorem UK_one_bounds {L : ℝ} (hL : 2 ≤ L) : 7 / 9 ≤ UK L 1 ∧ UK L 1 ≤ 1 := by
  sorry

theorem one_le_DK {L : ℝ} (hL : 0 < L) : 1 ≤ DK L := by
  sorry

end Chenciner
