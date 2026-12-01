/-
Blueprint D1–D5: the statements of `Chenciner/Blueprint/Balance.lean`, copied verbatim, closed by
`exact` from the theorems of `Chenciner/Period/*`.  (To discharge the skeleton: import this
directory in `Balance.lean` and replace each `sorry` by the corresponding `exact`.)
-/
import Chenciner.Period.Csc
import Chenciner.Period.IntegralCsc
import Chenciner.Period.SelfImages
import Chenciner.Period.Periodised
import Chenciner.Period.Derivative

open scoped BigOperators
open MeasureTheory Set

namespace Chenciner

example {x : ℝ} (hx : ∀ n : ℤ, x ≠ n) :
    HasSum (fun n : ℕ => (-1 : ℝ) ^ (n + 1) * (1 / (x - ((n : ℝ) + 1)) + 1 / (x + ((n : ℝ) + 1))))
      (Real.pi / Real.sin (Real.pi * x) - 1 / x) := by
  exact Period.hasSum_csc hx

example {L t : ℝ} (hL : 0 < L) (ht : 0 < t) (htL : t < L) :
    ∫ s in Ioi (0 : ℝ), (Real.exp (-(s * t)) + Real.exp (-(s * (L - t)))) / (1 + Real.exp (-(L * s)))
      = hper L t := by
  exact Period.integral_csc hL ht htL

example {L t : ℝ} (hL : 0 < L) (ht : 0 < t) (htL : t < L) :
    HasSum (fun m : ℕ => kK L (t + m * L) + kK L (((m : ℝ) + 1) * L - t)) (hper L t) := by
  exact Period.hasSum_kK_period hL ht htL

example {L t : ℝ} (hL : 0 < L) (ht : 0 < t) (htL : t < L) :
    HasSum (fun m : ℕ => UK L (t + m * L) - UK L (((m : ℝ) + 1) * L - t)) (hperD L t) := by
  exact Period.hasSum_UK_period hL ht htL

example {L : ℝ} (hL : 0 < L) :
    HasSum (fun m : ℕ => kK L (((m : ℝ) + 1) * L)) (Sself L / 2) := by
  exact Period.hasSum_kK_self hL

end Chenciner
