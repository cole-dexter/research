/-
Statement of the rigidity theorem for centred co-circular central configurations
(Chenciner's question; Problem 12 of Albouy–Cabral–Santos).

The theorem is due to the preprint hexagon:2610.00526 (C.-Y. Wu, "Rigidity of Newtonian
Centered Co-Circular Central Configurations", 24 Oct 2026).  This file only *states* it.
-/
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Algebra.BigOperators.Fin

open scoped BigOperators
open Complex

namespace Chenciner

/-- `IsCCC z m lam`: the bodies `z i` (as complex numbers) with masses `m i` form a *centred
co-circular central configuration* on the unit circle, with multiplier `lam`:

* every body lies on the unit circle centred at the origin,
* the bodies are pairwise distinct,
* the masses are positive,
* the Newtonian central-configuration equations hold **with centre the centre of the circle**:
  `∑_{j ≠ i} m_j (z_j - z_i) / |z_j - z_i|^3 = -lam • z_i`.

No centre-of-mass hypothesis appears: for `n ≥ 2` the equations force `lam > 0`
(`Chenciner.lam_pos`) and then `∑ m_i z_i = 0` (`Chenciner.centred`), so the origin *is* the
centre of mass.  (Units: `G = 1`, radius `1`; see `PaperTheorem` for the dimensional version.) -/
def IsCCC {n : ℕ} (z : Fin n → ℂ) (m : Fin n → ℝ) (lam : ℝ) : Prop :=
  (∀ i, ‖z i‖ = 1) ∧ Function.Injective z ∧ (∀ i, 0 < m i) ∧
    ∀ i, ∑ j ∈ Finset.univ.erase i, ((m j / ‖z j - z i‖ ^ 3 : ℝ) : ℂ) * (z j - z i)
      = -(lam : ℂ) * z i

/-- `IsRegularEqual z m`: all masses are equal and, up to a rotation `w` and a relabelling `σ`,
the bodies are the `n`-th roots of unity. -/
def IsRegularEqual {n : ℕ} (z : Fin n → ℂ) (m : Fin n → ℝ) : Prop :=
  (∀ i j, m i = m j) ∧
    ∃ (w : ℂ) (σ : Equiv.Perm (Fin n)), ‖w‖ = 1 ∧
      ∀ i : Fin n, z (σ i) = w * exp (2 * Real.pi * I * (i : ℂ) / (n : ℂ))

/-- **Main theorem (statement only).**  Every centred co-circular Newtonian central configuration
of `n` positive masses is the regular `n`-gon with equal masses.

The multiplier `lam` is universally quantified, i.e. the hypothesis is "there exists `lam`".
The statement is made for every `n : ℕ`: it is vacuous for `n = 0`, trivial for `n = 1`
(then `lam = 0`), elementary for `n = 2` (antipodal equal masses), and the content of the
preprint for `n ≥ 3`. -/
def MainTheorem : Prop :=
  ∀ (n : ℕ) (z : Fin n → ℂ) (m : Fin n → ℝ) (lam : ℝ), IsCCC z m lam → IsRegularEqual z m

/-- The converse (statement only): equal masses at the vertices of a regular `n`-gon inscribed in
the unit circle form a centred co-circular central configuration. -/
def Converse : Prop :=
  ∀ (n : ℕ) (z : Fin n → ℂ) (m : Fin n → ℝ), (∀ i, 0 < m i) → IsRegularEqual z m →
    ∃ lam : ℝ, IsCCC z m lam

/-- The theorem in the dimensional form of the preprint (Theorem 1 there): circle of centre `O`
and radius `R`, gravitational constant `G`, `n ≥ 3`, and the (redundant) hypothesis that `O` is the
centre of mass.  It follows from `MainTheorem` by an affine change of variables. -/
def PaperTheorem : Prop :=
  ∀ (n : ℕ) (r : Fin n → ℂ) (m : Fin n → ℝ) (O : ℂ) (R G lam : ℝ),
    3 ≤ n → 0 < R → 0 < G → (∀ i, 0 < m i) → Function.Injective r → (∀ i, ‖r i - O‖ = R) →
    (∑ i, (m i : ℂ) * (r i - O) = 0) →
    (∀ i, (G : ℂ) * ∑ j ∈ Finset.univ.erase i, ((m j / ‖r j - r i‖ ^ 3 : ℝ) : ℂ) * (r j - r i)
      = -(lam : ℂ) * (r i - O)) →
    (∀ i j, m i = m j) ∧
      ∃ (w : ℂ) (σ : Equiv.Perm (Fin n)), ‖w‖ = R ∧
        ∀ i : Fin n, r (σ i) = O + w * exp (2 * Real.pi * I * (i : ℂ) / (n : ℂ))

end Chenciner
