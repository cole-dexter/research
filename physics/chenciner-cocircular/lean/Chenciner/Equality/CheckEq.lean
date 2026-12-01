/-
Blueprint G1, G3: the statements of `Chenciner/Blueprint/Equality.lean`, copied verbatim, closed
by `exact` from the theorems of `Chenciner/Equality/ExpSum.lean` (namespace `Chenciner.Eq`).
-/
import Chenciner.Equality.ExpSumEq

open scoped BigOperators
open MeasureTheory Set

namespace Chenciner

variable {n : ℕ} (c : NormCfg n)

/-- **G1a.** -/
example {s : ℝ} (hs : 0 < s) :
    c.expSum s * (Real.exp s - 1) ≤ Real.exp (s * c.L) - 1 := by
  exact Eq.expSum_le c hs

/-- **G1b.** -/
example :
    c.Lsum (AK c.L)
      = ∫ s in Ioi (0 : ℝ), wL c.L s * pA s * (c.expSum s / (Real.exp (s * c.L) - 1)) := by
  exact Eq.Lsum_AK_eq_integral c

/-- **G1c.** -/
example {L : ℝ} (hL : 0 < L) :
    ∑' j : ℕ, AK L ((j : ℝ) + 1) = ∫ s in Ioi (0 : ℝ), wL L s * pA s * (1 / (Real.exp s - 1)) := by
  exact Eq.tsum_AK_eq_integral hL

/-- **G2** (re-derived from the proved D10). -/
example (hb : c.b = 1) : c.Lsum (AK c.L) = ∑' j : ℕ, AK c.L ((j : ℝ) + 1) := by
  exact Eq.Lsum_AK_eq c hb

/-- **G3.** -/
example (hb : c.b = 1) {s : ℝ} (hs : 0 < s) :
    c.expSum s * (Real.exp s - 1) = Real.exp (s * c.L) - 1 := by
  exact Eq.expSum_eq c hb hs

end Chenciner
