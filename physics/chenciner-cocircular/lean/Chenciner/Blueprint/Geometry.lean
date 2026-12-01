/- Blueprint §A: geometry and the extremal-pair normalisation (paper, Section 2 and 9).
Statements only. -/
import Chenciner.Defs
import Chenciner.Reduction
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

open scoped BigOperators
open Complex

namespace Chenciner

/-- **A6.** The cases `n ≤ 2` (trivial for `n ≤ 1`; antipodal equal masses for `n = 2`). -/
theorem main_small {n : ℕ} (hn : n ≤ 2) {z : Fin n → ℂ} {m : Fin n → ℝ} {lam : ℝ}
    (h : IsCCC z m lam) : IsRegularEqual z m := by
  sorry

/-- **A7a.** The central-configuration equations are invariant under complex conjugation. -/
theorem isCCC_conj {n : ℕ} {z : Fin n → ℂ} {m : Fin n → ℝ} {lam : ℝ} (h : IsCCC z m lam) :
    IsCCC (fun i => (starRingEnd ℂ) (z i)) m lam := by
  sorry

/-- **A7b.** So is the conclusion (relabel `i ↦ -i mod n`). -/
theorem isRegularEqual_conj {n : ℕ} {z : Fin n → ℂ} {m : Fin n → ℝ}
    (h : IsRegularEqual (fun i => (starRingEnd ℂ) (z i)) m) : IsRegularEqual z m := by
  sorry

/-- **A8a.** Chord length. -/
theorem norm_exp_sub_exp (α β : ℝ) :
    ‖exp (β * I) - exp (α * I)‖ = 2 * |Real.sin ((β - α) / 2)| := by
  sorry

/-- **A8b.** -/
theorem im_exp_mul_conj_exp (α β : ℝ) :
    (exp (β * I) * (starRingEnd ℂ) (exp (α * I))).im = Real.sin (β - α) := by
  sorry

/-- **A8c.** The radial and tangential equations in angular form (paper (7), before rescaling). -/
theorem rows_of_angles {n : ℕ} {z : Fin n → ℂ} {m : Fin n → ℝ} {lam : ℝ} (h : IsCCC z m lam)
    (w : ℂ) (hw : ‖w‖ = 1) (θ : Fin n → ℝ) (hθ : ∀ i, z i = w * exp (θ i * I)) (i : Fin n) :
    (∑ j ∈ Finset.univ.erase i, m j / |Real.sin ((θ j - θ i) / 2)| = 4 * lam) ∧
    (∑ j ∈ Finset.univ.erase i, m j * Real.cos ((θ j - θ i) / 2) /
        (Real.sin ((θ j - θ i) / 2) * |Real.sin ((θ j - θ i) / 2)|) = 0) := by
  sorry

/-- Angular (arc-length) distance between two points of the unit circle, in `[0, π]`. -/
noncomputable def arcDist (a b : ℂ) : ℝ := |Complex.arg (b / a)|

/-- **A9a.** Every angular representative is at least the arc distance. -/
theorem arcDist_le_abs {a b : ℂ} (ha : ‖a‖ = 1) {θ : ℝ} (h : b = a * exp (θ * I)) :
    arcDist a b ≤ |θ| := by
  sorry

theorem arcDist_le_pi (a b : ℂ) : arcDist a b ≤ Real.pi := by
  sorry

theorem arcDist_comm {a b : ℂ} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) : arcDist a b = arcDist b a := by
  sorry

/-- **A9b.** With at least three distinct points, every point has another one at arc distance
`< π`.  (This is the only place where `n ≥ 3` is used; it gives `L > 2`.  The paper derives the
stronger "every gap `< π`" from centring, which is not needed.) -/
theorem exists_arcDist_lt_pi {n : ℕ} (hn : 3 ≤ n) {z : Fin n → ℂ} (hz : ∀ i, ‖z i‖ = 1)
    (hinj : Function.Injective z) (i : Fin n) :
    ∃ j, j ≠ i ∧ arcDist (z i) (z j) < Real.pi := by
  sorry

/-- **A9.** The extremal-pair normalisation (paper, Section 2, (4)–(7)).  Choose `i0` maximising
`m_i / d_i`, `d_i = min_{j ≠ i} arcDist (z i) (z j)`, a nearest neighbour `i1`, conjugate if
necessary so that `i1` is in the positive direction, and rescale: `δ = d_{i0}`, `L = 2π/δ`,
`x_i = θ_i/δ`, `q_i = m_i / m_{i0}`. -/
theorem exists_normCfg {n : ℕ} (hn : 3 ≤ n) {z : Fin n → ℂ} {m : Fin n → ℝ} {lam : ℝ}
    (h : IsCCC z m lam) :
    ∃ (c : NormCfg n) (w : ℂ) (a : ℝ), ‖w‖ = 1 ∧ 0 < a ∧ (∀ i, m i = a * c.q i) ∧
      ((∀ i, z i = w * exp (2 * Real.pi * I * (c.x i : ℂ) / (c.L : ℂ))) ∨
       (∀ i, (starRingEnd ℂ) (z i) = w * exp (2 * Real.pi * I * (c.x i : ℂ) / (c.L : ℂ)))) := by
  sorry

/-- **A10.** The converse: the equal-mass regular polygon is a centred co-circular central
configuration, with `lam = (m/4) ∑_{j=1}^{n-1} csc (π j / n)`. -/
theorem converse : Converse := by
  sorry

/-- **A11.** The dimensional statement of the paper follows from `MainTheorem`. -/
theorem paperTheorem_of_main (h : MainTheorem) : PaperTheorem := by
  sorry

end Chenciner
