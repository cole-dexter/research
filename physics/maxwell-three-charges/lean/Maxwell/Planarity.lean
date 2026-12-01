/-
Maxwell's conjecture for three point charges: planarity and the charge map.

* `Maxwell.equilibria_subset_convexHull`: for positive charges every equilibrium lies in the convex
  hull of the charges (hence in their affine span: the plane of three non-collinear charges, the
  line of collinear ones).  [Dexter–Fable, Lemma 2.1]
* `Maxwell.equilibria_subset_affineSpan`: for affinely independent charges of arbitrary signs,
  not all zero, every equilibrium lies in the affine span of the charges.  [Kintali, Lemma 2.1]
* `Maxwell.field_eq_zero_iff_charge_map`: the charge-map lemma.  If the charges are affinely
  independent and `x = ∑ λ i • p i` with `∑ λ i = 1`, then `x` is an equilibrium for `ζ` iff `ζ` is
  proportional to `(λ i * ‖x - p i‖ ^ 3)`.  [Kintali, Lemma 2.2; Dexter–Fable, Lemma 2.2]

The theorem being formalised is due to Shiva Kintali (preprint, 1 August 2026).

Authors of this file: Cole Dexter, Fable 5.2
-/
import Maxwell.Potential
import Mathlib.Analysis.Convex.Combination
import Mathlib.LinearAlgebra.AffineSpace.Independent

open scoped BigOperators

namespace Maxwell

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {ι : Type*} [Fintype ι]

/-! ### Linear-algebra core -/

/-- If `∑ c i • (x - p i) = 0` then `(∑ c i) • x = ∑ c i • p i`. -/
theorem sum_smul_eq_of_sum_smul_sub_eq_zero {V : Type*} [AddCommGroup V] [Module ℝ V]
    {p : ι → V} {c : ι → ℝ} {x : V} (h : ∑ i, c i • (x - p i) = 0) :
    (∑ i, c i) • x = ∑ i, c i • p i := by
  simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul] at h
  exact sub_eq_zero.mp h

/-- **Core of the charge-map lemma.**  Let `p` be affinely independent and let `x = ∑ lam i • p i`
with `∑ lam i = 1`.  Then the kernel of `c ↦ ∑ c i • (x - p i)` is the line spanned by `lam`. -/
theorem sum_smul_sub_eq_zero_iff {V : Type*} [AddCommGroup V] [Module ℝ V]
    {p : ι → V} (hp : AffineIndependent ℝ p) {lam : ι → ℝ} (hlam : ∑ i, lam i = 1) {x : V}
    (hx : x = ∑ i, lam i • p i) (c : ι → ℝ) :
    ∑ i, c i • (x - p i) = 0 ↔ ∀ i, c i = (∑ j, c j) * lam i := by
  constructor
  · intro h
    have h1 := sum_smul_eq_of_sum_smul_sub_eq_zero h
    have h2 : ∑ i, (c i - (∑ j, c j) * lam i) • p i = 0 := by
      simp only [sub_smul, Finset.sum_sub_distrib, mul_smul, ← Finset.smul_sum, ← hx]
      exact sub_eq_zero.mpr h1.symm
    have h3 : ∑ i, (c i - (∑ j, c j) * lam i) = 0 := by
      simp [Finset.sum_sub_distrib, ← Finset.mul_sum, hlam]
    intro i
    have := hp.eq_zero_of_sum_eq_zero h3 h2 i (Finset.mem_univ i)
    linarith
  · intro h
    have h0 : ∑ i, lam i • (x - p i) = 0 := by
      simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hlam, one_smul, ← hx,
        sub_self]
    calc ∑ i, c i • (x - p i) = ∑ i, (∑ j, c j) • (lam i • (x - p i)) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [smul_smul, ← h i]
      _ = 0 := by rw [← Finset.smul_sum, h0, smul_zero]

/-! ### Positive charges: equilibria lie in the convex hull -/

/-- For positive charges, every equilibrium is a convex combination of the charges. -/
theorem equilibria_subset_convexHull [Nonempty ι] (p : ι → E) {ζ : ι → ℝ} (hζ : ∀ i, 0 < ζ i) :
    equilibria p ζ ⊆ convexHull ℝ (Set.range p) := by
  intro x hx
  obtain ⟨hne, hf⟩ := mem_equilibria_iff.mp hx
  set c : ι → ℝ := fun i => ζ i / ‖x - p i‖ ^ 3 with hc
  have hcpos : ∀ i, 0 < c i := fun i =>
    div_pos (hζ i) (pow_pos (norm_pos_iff.mpr (sub_ne_zero.mpr (hne i))) 3)
  have hC : 0 < ∑ i, c i := Finset.sum_pos (fun i _ => hcpos i) Finset.univ_nonempty
  have h1 : (∑ i, c i) • x = ∑ i, c i • p i := sum_smul_eq_of_sum_smul_sub_eq_zero hf
  have h2 : x = ∑ i, (c i / ∑ j, c j) • p i := by
    have : x = (∑ i, c i)⁻¹ • ((∑ i, c i) • x) := by
      rw [smul_smul, inv_mul_cancel₀ hC.ne', one_smul]
    rw [this, h1, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [smul_smul, div_eq_inv_mul]
  rw [h2]
  refine (convex_convexHull ℝ _).sum_mem (fun i _ => (div_pos (hcpos i) hC).le) ?_
    (fun i _ => subset_convexHull ℝ _ (Set.mem_range_self i))
  rw [← Finset.sum_div, div_self hC.ne']

/-- **Planarity (positive charges).**  Every equilibrium of positive charges lies in the affine
span of the charges: the plane of the charges if they are not collinear, their line if they are. -/
theorem equilibria_subset_affineSpan_of_pos [Nonempty ι] (p : ι → E) {ζ : ι → ℝ}
    (hζ : ∀ i, 0 < ζ i) : equilibria p ζ ⊆ affineSpan ℝ (Set.range p) :=
  (equilibria_subset_convexHull p hζ).trans (convexHull_subset_affineSpan _)

/-! ### Signed charges: planarity for affinely independent sites -/

/-- **Planarity (signed charges).**  If the sites are affinely independent and the charges are not
all zero, every equilibrium lies in the affine span of the sites. -/
theorem equilibria_subset_affineSpan {p : ι → E} (hp : AffineIndependent ℝ p) {ζ : ι → ℝ}
    (hζ : ∃ i, ζ i ≠ 0) : equilibria p ζ ⊆ affineSpan ℝ (Set.range p) := by
  intro x hx
  obtain ⟨hne, hf⟩ := mem_equilibria_iff.mp hx
  set c : ι → ℝ := fun i => ζ i / ‖x - p i‖ ^ 3 with hc
  have h1 : (∑ i, c i) • x = ∑ i, c i • p i := sum_smul_eq_of_sum_smul_sub_eq_zero hf
  by_cases hC : ∑ i, c i = 0
  · exfalso
    rw [hC, zero_smul] at h1
    obtain ⟨i, hi⟩ := hζ
    have := hp.eq_zero_of_sum_eq_zero hC h1.symm i (Finset.mem_univ i)
    have hn : ‖x - p i‖ ^ 3 ≠ 0 := pow_ne_zero 3 (norm_ne_zero_iff.mpr (sub_ne_zero.mpr (hne i)))
    exact hi (by simpa [hc, hn] using this)
  · have hw : ∑ i, c i / ∑ j, c j = 1 := by rw [← Finset.sum_div, div_self hC]
    have h2 : x = ∑ i, (c i / ∑ j, c j) • p i := by
      have : x = (∑ i, c i)⁻¹ • ((∑ i, c i) • x) := by
        rw [smul_smul, inv_mul_cancel₀ hC, one_smul]
      rw [this, h1, Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [smul_smul, div_eq_inv_mul]
    rw [h2, ← Finset.univ.affineCombination_eq_linear_combination p _ hw]
    exact affineCombination_mem_affineSpan hw p

/-! ### The charge map -/

/-- **Charge-map lemma.**  Let the sites `p` be affinely independent, and let
`x = ∑ lam i • p i` with `∑ lam i = 1` be a point of their affine span other than the sites.  Then
the field of the charges `ζ` vanishes at `x` iff `ζ` is proportional to
`(lam i * ‖x - p i‖ ^ 3)`. -/
theorem field_eq_zero_iff_charge_map {p : ι → E} (hp : AffineIndependent ℝ p) {lam : ι → ℝ}
    (hlam : ∑ i, lam i = 1) {x : E} (hx : x = ∑ i, lam i • p i) (hne : ∀ i, x ≠ p i)
    (ζ : ι → ℝ) :
    field p ζ x = 0 ↔ ∃ t : ℝ, ∀ i, ζ i = t * (lam i * ‖x - p i‖ ^ 3) := by
  have hn : ∀ i, ‖x - p i‖ ^ 3 ≠ 0 := fun i =>
    pow_ne_zero 3 (norm_ne_zero_iff.mpr (sub_ne_zero.mpr (hne i)))
  unfold field
  rw [sum_smul_sub_eq_zero_iff hp hlam hx]
  constructor
  · intro h
    refine ⟨∑ j, ζ j / ‖x - p j‖ ^ 3, fun i => ?_⟩
    have := h i
    rw [div_eq_iff (hn i)] at this
    rw [this]; ring
  · rintro ⟨t, ht⟩ i
    have hc : ∀ j, ζ j / ‖x - p j‖ ^ 3 = t * lam j := fun j => by
      rw [ht j, div_eq_iff (hn j)]; ring
    simp only [hc, ← Finset.mul_sum, hlam, mul_one]

/-- The charge map in terms of equilibria. -/
theorem mem_equilibria_iff_charge_map {p : ι → E} (hp : AffineIndependent ℝ p) {lam : ι → ℝ}
    (hlam : ∑ i, lam i = 1) {x : E} (hx : x = ∑ i, lam i • p i) (hne : ∀ i, x ≠ p i)
    (ζ : ι → ℝ) :
    x ∈ equilibria p ζ ↔ ∃ t : ℝ, ∀ i, ζ i = t * (lam i * ‖x - p i‖ ^ 3) := by
  rw [mem_equilibria_iff, ← field_eq_zero_iff_charge_map hp hlam hx hne]
  exact and_iff_right hne

/-- For positive charges at affinely independent sites, the barycentric coordinates of an
equilibrium are all positive: the equilibrium lies in the open simplex spanned by the charges
(the open triangle, for three charges).  [Dexter–Fable, Lemma 2.1] -/
theorem barycentric_pos_of_mem_equilibria [Nonempty ι] {p : ι → E} (hp : AffineIndependent ℝ p)
    {lam : ι → ℝ} (hlam : ∑ i, lam i = 1) {x : E} (hx : x = ∑ i, lam i • p i)
    {ζ : ι → ℝ} (hζ : ∀ i, 0 < ζ i) (hmem : x ∈ equilibria p ζ) : ∀ i, 0 < lam i := by
  obtain ⟨hne, hf⟩ := mem_equilibria_iff.mp hmem
  have hcpos : ∀ i, 0 < ζ i / ‖x - p i‖ ^ 3 := fun i =>
    div_pos (hζ i) (pow_pos (norm_pos_iff.mpr (sub_ne_zero.mpr (hne i))) 3)
  have hC : 0 < ∑ i, ζ i / ‖x - p i‖ ^ 3 :=
    Finset.sum_pos (fun i _ => hcpos i) Finset.univ_nonempty
  have h := (sum_smul_sub_eq_zero_iff hp hlam hx _).mp hf
  intro i
  have h1 := hcpos i
  rw [h i] at h1
  exact (pos_iff_pos_of_mul_pos h1).mp hC

end Maxwell
