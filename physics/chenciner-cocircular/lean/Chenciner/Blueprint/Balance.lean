/- Blueprint §D: periodisation of the kernel and the two balance identities
(paper, Section 4, (14)–(19), and Appendix A).  Statements only. -/
import Chenciner.Blueprint.Kernels
import Chenciner.Quadrature.Lemma1
import Chenciner.Lift
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Cotangent

open scoped BigOperators
open MeasureTheory Set

namespace Chenciner

/-- **D1.** Mittag-Leffler expansion of the cosecant, obtained from Mathlib's `cot_series_rep`
via `csc y = cot (y/2) - cot y`:
`π / sin (π x) = 1/x + ∑_{n ≥ 1} (-1)^n (1/(x - n) + 1/(x + n))`. -/
theorem hasSum_csc {x : ℝ} (hx : ∀ n : ℤ, x ≠ n) :
    HasSum (fun n : ℕ => (-1 : ℝ) ^ (n + 1) * (1 / (x - ((n : ℝ) + 1)) + 1 / (x + ((n : ℝ) + 1))))
      (Real.pi / Real.sin (Real.pi * x) - 1 / x) := by
  sorry

/-- **D2.** Eq. (14), integral form (replaces the keyhole contour of Appendix A):
`∫_0^∞ (e^{-st} + e^{-s(L-t)}) / (1 + e^{-Ls}) ds = (π/L) csc (π t / L)`. -/
theorem integral_csc {L t : ℝ} (hL : 0 < L) (ht : 0 < t) (htL : t < L) :
    ∫ s in Ioi (0 : ℝ), (Real.exp (-(s * t)) + Real.exp (-(s * (L - t)))) / (1 + Real.exp (-(L * s)))
      = hper L t := by
  sorry

/-- **D3.** Eq. (14): the `L`-periodisation of `k` is the circular kernel. -/
theorem hasSum_kK_period {L t : ℝ} (hL : 0 < L) (ht : 0 < t) (htL : t < L) :
    HasSum (fun m : ℕ => kK L (t + m * L) + kK L (((m : ℝ) + 1) * L - t)) (hper L t) := by
  sorry

/-- **D4.** The differentiated periodisation (paper: "(7) gives exactly zero lifted derivative
row as well"). -/
theorem hasSum_UK_period {L t : ℝ} (hL : 0 < L) (ht : 0 < t) (htL : t < L) :
    HasSum (fun m : ℕ => UK L (t + m * L) - UK L (((m : ℝ) + 1) * L - t)) (hperD L t) := by
  sorry

/-- **D5.** Eq. (15): `2 ∑_{m ≥ 1} k(mL) = 2 log 2 / L`. -/
theorem hasSum_kK_self {L : ℝ} (hL : 0 < L) :
    HasSum (fun m : ℕ => kK L (((m : ℝ) + 1) * L)) (Sself L / 2) := by
  sorry

variable {n : ℕ} (c : NormCfg n)

/- **D6a–c** (`NormCfg.b_pos`, `b_le_one`, `sepSource_left`, `sepSource_right`) are proved in
`Chenciner/Lift.lean`. -/

/-- **D6d.** Absolute summability of exterior sums for kernels with `|K(t)| ≤ C t⁻²`. -/
theorem NormCfg.summable_left {K : ℝ → ℝ} {C : ℝ} (hK : ∀ t, c.b ≤ t → |K t| ≤ C / t ^ 2) :
    Summable (fun p => c.srcQ p * K (c.leftT p)) ∧ Summable (fun p => c.srcQ p * K (c.rightT p)) := by
  sorry

/-- **D7.** The lifted radial rows at the anchors `0` and `1` (paper (16)); the self-image
terms `S q_i` are kept. -/
theorem NormCfg.radial_row_zero :
    Real.pi / c.L * c.κ
      = c.Lsum (kK c.L) + c.Rsum (fun t => kK c.L (t + 1)) + c.b * kK c.L 1 - Sself c.L := by
  sorry

theorem NormCfg.radial_row_one :
    Real.pi / c.L * c.κ
      = c.Rsum (kK c.L) + c.Lsum (fun t => kK c.L (t + 1)) + kK c.L 1 - c.b * Sself c.L := by
  sorry

/-- **D8.** Eq. (17): `𝓛_C - 𝓡_C = (1 - b) D`. -/
theorem NormCfg.balance_C :
    c.Lsum (fun t => kK c.L t - kK c.L (t + 1)) - c.Rsum (fun t => kK c.L t - kK c.L (t + 1))
      = (1 - c.b) * DK c.L := by
  sorry

/-- **D9.** Eq. (18): the two torque balances. -/
theorem NormCfg.torque_zero :
    c.Lsum (UK c.L) - c.Rsum (fun t => UK c.L (t + 1)) = c.b * UK c.L 1 := by
  sorry

theorem NormCfg.torque_one :
    c.Rsum (UK c.L) - c.Lsum (fun t => UK c.L (t + 1)) = UK c.L 1 := by
  sorry

/-- **D10.** Eq. (19): the two balance identities. -/
theorem NormCfg.balance_AB :
    c.Lsum (AK c.L) + c.Rsum (BK c.L) = UK c.L 1 + (1 - c.b) * DK c.L := by
  sorry

theorem NormCfg.balance_BA :
    c.Lsum (BK c.L) + c.Rsum (AK c.L) = c.b * UK c.L 1 - (1 - c.b) * DK c.L := by
  sorry

end Chenciner
