/-
Blueprint E1, F1', F4, F5, F6: the statements of `Chenciner/Blueprint/Mixed.lean`, copied
verbatim, closed by `exact` from the theorems of `Chenciner/Mixed/*` (namespace `Chenciner.Mix`).
-/
import Chenciner.Mixed.Exterior
import Chenciner.Mixed.Gamma

open scoped BigOperators
open MeasureTheory Set

namespace Chenciner

variable {n : ℕ} (c : NormCfg n)

/-- **E1.** -/
example : cfun c.b * c.Rsum (BK c.L) ≤ c.Rsum (AK c.L) := by
  exact Mix.Rsum_AK_ge c

example : c.Lsum (AK c.L) ≤ c.Lsum (BK c.L) := by
  exact Mix.Lsum_AK_le c

example : 0 ≤ c.Lsum (AK c.L) := by
  exact Mix.Lsum_AK_nonneg c

/-- **F1'.** -/
example : c.Lsum (fK c.L) = c.Lsum (AK c.L) - c.Lsum (BK c.L) / 4 := by
  exact Mix.Lsum_fK c

example : c.Rsum (gK c.L) = c.Rsum (BK c.L) - c.Rsum (AK c.L) / 4 := by
  exact Mix.Rsum_gK c

/-- **F4.** -/
example : ConvexOn ℝ (Ioi 0) (fun u => u * gInf u) := by
  exact Mix.convexOn_mul_gInf

/-- **F5.** -/
example {b : ℝ} (hb : 7 / 10 ≤ b) (hb1 : b ≤ 1) :
    b * ∑' j : ℕ, gInf (((j : ℝ) + 1) * b) - ∑' j : ℕ, gInf ((j : ℝ) + 1)
      ≤ (1 - b) / (3 / 10) *
        (7 / 10 * ∑' j : ℕ, gInf (((j : ℝ) + 1) * (7 / 10)) - ∑' j : ℕ, gInf ((j : ℝ) + 1)) := by
  exact Mix.gamma_chord hb hb1

/-- **F6.** -/
example :
    7 / 10 * ∑' j : ℕ, gInf (((j : ℝ) + 1) * (7 / 10)) - ∑' j : ℕ, gInf ((j : ℝ) + 1)
      < 13 / 9 * (3 / 10) := by
  exact Mix.gamma_endpoint

end Chenciner
