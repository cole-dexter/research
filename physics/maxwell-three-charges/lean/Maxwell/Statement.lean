/-
Maxwell's conjecture for three point charges: formal statement.

Authors: Cole Dexter, Fable 5.2
-/
import Mathlib

open scoped BigOperators

namespace Maxwell

/-- The potential of point charges `ζ i > 0` placed at the points `p i` of a Euclidean space:
`V(x) = ∑ i, ζ i / ‖x - p i‖`. -/
noncomputable def potential {n : ℕ} (p : Fin 3 → EuclideanSpace ℝ (Fin n)) (ζ : Fin 3 → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∑ i, ζ i / ‖x - p i‖

/-- The set of equilibrium points: points other than the charges at which the differential of the
potential vanishes. -/
def equilibria {n : ℕ} (p : Fin 3 → EuclideanSpace ℝ (Fin n)) (ζ : Fin 3 → ℝ) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  {x | (∀ i, x ≠ p i) ∧ fderiv ℝ (potential p ζ) x = 0}

/-- **Maxwell's conjecture for three charges.** Three positive point charges at distinct points of
a Euclidean space of dimension at least two have at most four equilibrium points. -/
def ThreeChargeConjecture : Prop :=
  ∀ (n : ℕ), 2 ≤ n → ∀ (p : Fin 3 → EuclideanSpace ℝ (Fin n)), Function.Injective p →
    ∀ (ζ : Fin 3 → ℝ), (∀ i, 0 < ζ i) → (equilibria p ζ).encard ≤ 4

end Maxwell
