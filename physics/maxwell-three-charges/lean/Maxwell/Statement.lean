/-
Maxwell's conjecture for three point charges: formal statements.

Priority: the theorem is due to Shiva Kintali, *A Sharp Maxwell Bound for Three Point Charges*,
preprint dated 1 August 2026 (signed charges in `ℝ³`, assuming the critical set is finite).
An independent proof for positive charges (no finiteness hypothesis needed) was given by
Cole Dexter and Fable 5.2 (December 2026).

This file contains *statements only* (as `Prop`-valued definitions); nothing here is asserted.
See `BLUEPRINT.md` for the status of the proof.

Authors of this file: Cole Dexter, Fable 5.2
-/
import Maxwell.Potential
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

open scoped BigOperators

namespace Maxwell

/-- **Maxwell's conjecture for three positive charges** (original formulation of this project).
Three positive point charges at distinct points of a Euclidean space of dimension at least two
have at most four equilibrium points.

Remarks on the formulation (see `BLUEPRINT.md`, §1):
* `equilibria` excludes the charges themselves, so the junk value of `fderiv` at a charge (where
  the potential, with Lean's convention `ζ / 0 = 0`, is not differentiable) plays no role; away
  from the charges the potential is differentiable (`Maxwell.hasFDerivAt_potential`), so
  `fderiv = 0` there has its usual meaning (`Maxwell.mem_equilibria_iff`).
* `Function.Injective p` says that the three charges are at distinct points.
* `encard ≤ 4` asserts finiteness as well as the bound; degenerate equilibria are included.
* The hypothesis `2 ≤ n` is harmless but not needed: see `ThreeChargeTheorem`. -/
def ThreeChargeConjecture : Prop :=
  ∀ (n : ℕ), 2 ≤ n → ∀ (p : Fin 3 → EuclideanSpace ℝ (Fin n)), Function.Injective p →
    ∀ (ζ : Fin 3 → ℝ), (∀ i, 0 < ζ i) → (equilibria p ζ).encard ≤ 4

/-- **Three positive charges, dimension-free form.**  Three positive point charges at distinct
points of any real inner product space (of any dimension, finite or not) have at most four
equilibrium points.  In dimension one this holds because collinear charges have exactly two
equilibria; in dimension zero there are no three distinct points. -/
def ThreeChargeTheorem.{u} : Prop :=
  ∀ (E : Type u) [NormedAddCommGroup E] [InnerProductSpace ℝ E] (p : Fin 3 → E),
    Function.Injective p → ∀ (ζ : Fin 3 → ℝ), (∀ i, 0 < ζ i) → (equilibria p ζ).encard ≤ 4

/-- The refined statement for positive charges: exactly two equilibria in the collinear case. -/
def ThreeChargeCollinear.{u} : Prop :=
  ∀ (E : Type u) [NormedAddCommGroup E] [InnerProductSpace ℝ E] (p : Fin 3 → E),
    Function.Injective p → Collinear ℝ (Set.range p) →
    ∀ (ζ : Fin 3 → ℝ), (∀ i, 0 < ζ i) → (equilibria p ζ).encard = 2

/-- **Kintali's theorem** (signed charges).  Let three distinct points of `ℝ³` carry non-zero
real charges.  If the set of equilibria is finite, it has at most four elements; at most two if
the sites are collinear; and at most three if the sites are not collinear and the charges sum to
zero.  (The finiteness hypothesis cannot be dropped: for the sites `(-1,0,0), (0,0,0), (1,0,0)`
and charges `(-2√2, 2, -2√2)` the unit circle in the plane `x₁ = 0` consists of equilibria.) -/
def KintaliTheorem : Prop :=
  ∀ (p : Fin 3 → EuclideanSpace ℝ (Fin 3)), Function.Injective p →
    ∀ (q : Fin 3 → ℝ), (∀ i, q i ≠ 0) → (equilibria p q).Finite →
      (equilibria p q).encard ≤ 4 ∧
      (Collinear ℝ (Set.range p) → (equilibria p q).encard ≤ 2) ∧
      (¬ Collinear ℝ (Set.range p) → ∑ i, q i = 0 → (equilibria p q).encard ≤ 3)

/-- The dimension-free statement implies the original formulation. -/
theorem threeChargeConjecture_of_threeChargeTheorem (h : ThreeChargeTheorem.{0}) :
    ThreeChargeConjecture :=
  fun n _ p hp ζ hζ => h (EuclideanSpace ℝ (Fin n)) p hp ζ hζ

end Maxwell
