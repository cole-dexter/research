/-
Blueprint D6'–D10: the statements of `Chenciner/Blueprint/Balance.lean`, copied verbatim, closed
by `exact` from the theorems of `Chenciner/Balance/*` (namespace `Chenciner.Bal`).
-/
import Chenciner.Balance.Rows

open scoped BigOperators
open MeasureTheory Set

namespace Chenciner

variable {n : ℕ} (c : NormCfg n)

/-- **D6d.** -/
example {K : ℝ → ℝ} {C : ℝ} (hK : ∀ t, c.b ≤ t → |K t| ≤ C / t ^ 2) :
    Summable (fun p => c.srcQ p * K (c.leftT p)) ∧ Summable (fun p => c.srcQ p * K (c.rightT p)) := by
  exact Bal.summable_left c hK

/-- **D7.** -/
example :
    Real.pi / c.L * c.κ
      = c.Lsum (kK c.L) + c.Rsum (fun t => kK c.L (t + 1)) + c.b * kK c.L 1 - Sself c.L := by
  exact Bal.radial_row_zero c

example :
    Real.pi / c.L * c.κ
      = c.Rsum (kK c.L) + c.Lsum (fun t => kK c.L (t + 1)) + kK c.L 1 - c.b * Sself c.L := by
  exact Bal.radial_row_one c

/-- **D8.** -/
example :
    c.Lsum (fun t => kK c.L t - kK c.L (t + 1)) - c.Rsum (fun t => kK c.L t - kK c.L (t + 1))
      = (1 - c.b) * DK c.L := by
  exact Bal.balance_C c

/-- **D9.** -/
example :
    c.Lsum (UK c.L) - c.Rsum (fun t => UK c.L (t + 1)) = c.b * UK c.L 1 := by
  exact Bal.torque_zero c

example :
    c.Rsum (UK c.L) - c.Lsum (fun t => UK c.L (t + 1)) = UK c.L 1 := by
  exact Bal.torque_one c

/-- **D10.** -/
example :
    c.Lsum (AK c.L) + c.Rsum (BK c.L) = UK c.L 1 + (1 - c.b) * DK c.L := by
  exact Bal.balance_AB c

example :
    c.Lsum (BK c.L) + c.Rsum (AK c.L) = c.b * UK c.L 1 - (1 - c.b) * DK c.L := by
  exact Bal.balance_BA c

end Chenciner
