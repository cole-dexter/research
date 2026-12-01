/-
Blueprint G1a, G4, G5: the statements of `Chenciner/Blueprint/Equality.lean`, copied verbatim
(with `variable {n : ℕ} (c : NormCfg n)` as there), closed by `exact` from the theorems of
`Chenciner/Equality/*` (namespace `Chenciner.EqCase`).
-/
import Chenciner.Equality.ExpSum
import Chenciner.Equality.ExpSumLe
import Chenciner.Equality.Assembly
import Chenciner.Geometry.Check

open scoped BigOperators
open MeasureTheory Set

namespace Chenciner

variable {n : ℕ} (c : NormCfg n)

/-- **G1a.** -/
example {s : ℝ} (hs : 0 < s) :
    c.expSum s * (Real.exp s - 1) ≤ Real.exp (s * c.L) - 1 := by
  exact EqCase.expSum_le c hs

/-- **G4.** -/
example (F : Finset ℝ) (a : ℝ → ℝ)
    (h : ∀ s : ℝ, 0 < s → ∑ y ∈ F, a y * Real.exp (s * y) = 0) : ∀ y ∈ F, a y = 0 := by
  exact EqCase.exp_sum_unique F a h

/-- **G5.** -/
example
    (h : ∀ s : ℝ, 0 < s → c.expSum s * (Real.exp s - 1) = Real.exp (s * c.L) - 1) :
    c.L = n ∧ (∀ i, c.q i = 1) ∧ ∃ σ : Equiv.Perm (Fin n), ∀ i, c.x (σ i) = (i : ℝ) := by
  exact EqCase.lattice_of_expSum_eq c h

end Chenciner

open Chenciner in
#print axioms Geom.exists_normCfg
open Chenciner in
#print axioms Geom.converse
open Chenciner in
#print axioms Geom.paperTheorem_of_main
open Chenciner in
#print axioms EqCase.mainTheorem_of_expSum_eq
open Chenciner in
#print axioms EqCase.expSum_le
