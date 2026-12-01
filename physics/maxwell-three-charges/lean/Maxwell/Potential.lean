/-
Maxwell's conjecture for three point charges: the potential, its gradient, and the equilibria.

The theorem being formalised (at most four equilibria for three point charges) is due to
Shiva Kintali, *A Sharp Maxwell Bound for Three Point Charges*, preprint, 1 August 2026.
An independent proof for positive charges is due to Cole Dexter and Fable 5.2 (December 2026).

Authors of this file: Cole Dexter, Fable 5.2
-/
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Data.Set.Card

open scoped BigOperators

namespace Maxwell

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {ι : Type*} [Fintype ι]

/-- The potential of point charges `ζ i` placed at the points `p i` of a real inner product
space: `V(x) = ∑ i, ζ i / ‖x - p i‖`.  (At a charge the summand is `ζ i / 0 = 0`; the value there
is never used.) -/
noncomputable def potential (p : ι → E) (ζ : ι → ℝ) (x : E) : ℝ :=
  ∑ i, ζ i / ‖x - p i‖

/-- The electric field `-∇V(x) = ∑ i, (ζ i / ‖x - p i‖ ^ 3) • (x - p i)`. -/
noncomputable def field (p : ι → E) (ζ : ι → ℝ) (x : E) : E :=
  ∑ i, (ζ i / ‖x - p i‖ ^ 3) • (x - p i)

/-- The set of equilibrium points: points other than the charges at which the differential of the
potential vanishes. -/
def equilibria (p : ι → E) (ζ : ι → ℝ) : Set E :=
  {x | (∀ i, x ≠ p i) ∧ fderiv ℝ (potential p ζ) x = 0}

/-- The derivative of `x ↦ 1 / ‖x - a‖` away from `a`. -/
theorem hasFDerivAt_inv_norm_sub {a x : E} (hx : x ≠ a) :
    HasFDerivAt (fun y : E => (‖y - a‖)⁻¹)
      ((-(‖x - a‖ ^ 3)⁻¹) • innerSL ℝ (x - a)) x := by
  have hne : x - a ≠ 0 := sub_ne_zero.mpr hx
  have hn : ‖x - a‖ ≠ 0 := norm_ne_zero_iff.mpr hne
  have hpos : 0 < ‖x - a‖ := norm_pos_iff.mpr hne
  have h1 : HasFDerivAt (fun y : E => y - a) (ContinuousLinearMap.id ℝ E) x :=
    (hasFDerivAt_id x).sub_const a
  have h2 := h1.norm_sq
  have h3 := h2.sqrt (by positivity)
  have h4 : HasFDerivAt (fun y : E => ‖y - a‖)
      ((1 / (2 * ‖x - a‖)) • (2 • (innerSL ℝ (x - a)).comp (ContinuousLinearMap.id ℝ E))) x := by
    have := h3
    simp only [Real.sqrt_sq (norm_nonneg _)] at this
    exact this
  have h5 := (hasDerivAt_inv hn).comp_hasFDerivAt x h4
  have heq : ((-(‖x - a‖ ^ 3)⁻¹) • innerSL ℝ (x - a) : E →L[ℝ] ℝ) =
      (-(‖x - a‖ ^ 2)⁻¹) •
        ((1 / (2 * ‖x - a‖)) • (2 • (innerSL ℝ (x - a)).comp (ContinuousLinearMap.id ℝ E))) := by
    refine ContinuousLinearMap.ext fun v => ?_
    simp only [smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.id_apply, smul_eq_mul, nsmul_eq_mul]
    field_simp
    norm_num
  rw [heq]
  exact h5

/-- The potential is differentiable away from the charges, with differential
`v ↦ -⟪field p ζ x, v⟫`. -/
theorem hasFDerivAt_potential (p : ι → E) (ζ : ι → ℝ) {x : E} (hx : ∀ i, x ≠ p i) :
    HasFDerivAt (potential p ζ) (-(innerSL ℝ (field p ζ x))) x := by
  have h : ∀ i ∈ (Finset.univ : Finset ι), HasFDerivAt (fun y : E => ζ i / ‖y - p i‖)
      (ζ i • ((-(‖x - p i‖ ^ 3)⁻¹) • innerSL ℝ (x - p i))) x := by
    intro i _
    simpa [div_eq_mul_inv] using (hasFDerivAt_inv_norm_sub (hx i)).const_mul (ζ i)
  have hsum := HasFDerivAt.fun_sum h
  have heq : (fun y : E => ∑ i, ζ i / ‖y - p i‖) = potential p ζ := rfl
  rw [heq] at hsum
  have hd : (-(innerSL ℝ (field p ζ x)) : E →L[ℝ] ℝ) =
      ∑ i, ζ i • ((-(‖x - p i‖ ^ 3)⁻¹) • innerSL ℝ (x - p i)) := by
    refine ContinuousLinearMap.ext fun v => ?_
    simp only [field, neg_apply, innerSL_apply_apply, sum_inner,
    sum_apply, smul_apply, smul_eq_mul, inner_smul_left,
    RCLike.conj_to_real, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  rw [hd]
  exact hsum

/-- **Gradient formula.** Away from the charges, `∇V = -field`. -/
theorem hasGradientAt_potential (p : ι → E) (ζ : ι → ℝ) [CompleteSpace E] {x : E}
    (hx : ∀ i, x ≠ p i) : HasGradientAt (potential p ζ) (-(field p ζ x)) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have h := hasFDerivAt_potential p ζ hx
  have he : (InnerProductSpace.toDual ℝ E) (-(field p ζ x)) = -(innerSL ℝ (field p ζ x)) := by
    refine ContinuousLinearMap.ext fun v => ?_
    simp [InnerProductSpace.toDual_apply_apply]
  rw [he]
  exact h

/-- A point is an equilibrium iff it is not a charge and the field vanishes there. -/
theorem mem_equilibria_iff {p : ι → E} {ζ : ι → ℝ} {x : E} :
    x ∈ equilibria p ζ ↔ (∀ i, x ≠ p i) ∧ field p ζ x = 0 := by
  refine and_congr_right fun hx => ?_
  rw [(hasFDerivAt_potential p ζ hx).fderiv]
  constructor
  · intro h
    have := congrArg (fun f : E →L[ℝ] ℝ => f (field p ζ x)) h
    simpa using this
  · intro h
    simp [h]

end Maxwell
