/-
Blueprint A6–A12: the statements of `Chenciner/Blueprint/Geometry.lean`, copied verbatim, closed
by `exact` from the theorems of `Chenciner/Geometry/*` (namespace `Chenciner.Geom`).  The only
difference is that the skeleton's definition `arcDist` is `Geom.arcDist` here (same body).
To discharge the skeleton: import this directory in `Blueprint/Geometry.lean`, replace the
skeleton's `arcDist` by `Geom.arcDist` (or keep it: the two are definitionally equal, so the
`exact`s below still typecheck), and replace each `sorry` by the corresponding `exact`.
-/
import Chenciner.Geometry.Basic
import Chenciner.Geometry.Arc
import Chenciner.Geometry.Converse
import Chenciner.Geometry.Normalise

open scoped BigOperators
open Complex

namespace Chenciner

open Geom (arcDist)

/-- **A6.** -/
example {n : ℕ} (hn : n ≤ 2) {z : Fin n → ℂ} {m : Fin n → ℝ} {lam : ℝ}
    (h : IsCCC z m lam) : IsRegularEqual z m := by
  exact Geom.main_small hn h

/-- **A7a.** -/
example {n : ℕ} {z : Fin n → ℂ} {m : Fin n → ℝ} {lam : ℝ} (h : IsCCC z m lam) :
    IsCCC (fun i => (starRingEnd ℂ) (z i)) m lam := by
  exact Geom.isCCC_conj h

/-- **A7b.** -/
example {n : ℕ} {z : Fin n → ℂ} {m : Fin n → ℝ}
    (h : IsRegularEqual (fun i => (starRingEnd ℂ) (z i)) m) : IsRegularEqual z m := by
  exact Geom.isRegularEqual_conj h

/-- **A8a.** -/
example (α β : ℝ) :
    ‖exp (β * I) - exp (α * I)‖ = 2 * |Real.sin ((β - α) / 2)| := by
  exact Geom.norm_exp_sub_exp α β

/-- **A8b.** -/
example (α β : ℝ) :
    (exp (β * I) * (starRingEnd ℂ) (exp (α * I))).im = Real.sin (β - α) := by
  exact Geom.im_exp_mul_conj_exp α β

/-- **A8c.** -/
example {n : ℕ} {z : Fin n → ℂ} {m : Fin n → ℝ} {lam : ℝ} (h : IsCCC z m lam)
    (w : ℂ) (hw : ‖w‖ = 1) (θ : Fin n → ℝ) (hθ : ∀ i, z i = w * exp (θ i * I)) (i : Fin n) :
    (∑ j ∈ Finset.univ.erase i, m j / |Real.sin ((θ j - θ i) / 2)| = 4 * lam) ∧
    (∑ j ∈ Finset.univ.erase i, m j * Real.cos ((θ j - θ i) / 2) /
        (Real.sin ((θ j - θ i) / 2) * |Real.sin ((θ j - θ i) / 2)|) = 0) := by
  exact Geom.rows_of_angles h w hw θ hθ i

/-- The skeleton's definition of `arcDist`. -/
example (a b : ℂ) : arcDist a b = |Complex.arg (b / a)| := rfl

/-- **A9a.** -/
example {a b : ℂ} (ha : ‖a‖ = 1) {θ : ℝ} (h : b = a * exp (θ * I)) :
    arcDist a b ≤ |θ| := by
  exact Geom.arcDist_le_abs ha h

example (a b : ℂ) : arcDist a b ≤ Real.pi := by
  exact Geom.arcDist_le_pi a b

example {a b : ℂ} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) : arcDist a b = arcDist b a := by
  exact Geom.arcDist_comm ha hb

/-- **A9b.** -/
example {n : ℕ} (hn : 3 ≤ n) {z : Fin n → ℂ} (hz : ∀ i, ‖z i‖ = 1)
    (hinj : Function.Injective z) (i : Fin n) :
    ∃ j, j ≠ i ∧ arcDist (z i) (z j) < Real.pi := by
  exact Geom.exists_arcDist_lt_pi hn hz hinj i

/-- **A10** (`exists_normCfg`; numbered A9 in the skeleton's docstring). -/
example {n : ℕ} (hn : 3 ≤ n) {z : Fin n → ℂ} {m : Fin n → ℝ} {lam : ℝ}
    (h : IsCCC z m lam) :
    ∃ (c : NormCfg n) (w : ℂ) (a : ℝ), ‖w‖ = 1 ∧ 0 < a ∧ (∀ i, m i = a * c.q i) ∧
      ((∀ i, z i = w * exp (2 * Real.pi * I * (c.x i : ℂ) / (c.L : ℂ))) ∨
       (∀ i, (starRingEnd ℂ) (z i) = w * exp (2 * Real.pi * I * (c.x i : ℂ) / (c.L : ℂ)))) := by
  exact Geom.exists_normCfg hn h

/-- **A11.** -/
example : Converse := by
  exact Geom.converse

/-- **A12.** -/
example (h : MainTheorem) : PaperTheorem := by
  exact Geom.paperTheorem_of_main h

end Chenciner
