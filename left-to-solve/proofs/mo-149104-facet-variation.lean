import Mathlib

/-!
# Facet variation for MathOverflow 149104

These lemmas concern a differentiable family of polyhedra at a regular
parameter. The geometric inputs are the support formula for volume, the
normal flux formula for its derivative, and the strict support inequalities
at the other facets' centroids. The splitting argument also assumes
centroid separation and an error bound. The optimality corollary assumes
the existence of feasible one-sided variations with the stated derivatives.

The file proves consequences of those inputs. It does not construct a
polyhedron, justify the geometric inputs, or prove existence of a maximizer.

Credit @cole-dexter and GPT-6 via Codex
Source https://mathoverflow.net/questions/149104
-/

open Filter
open scoped Topology InnerProductSpace

namespace FacetVariation

variable {ι E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Differentiate the support formula in dimension three, then eliminate the
support derivatives with the flux formula. The area derivatives may be nonzero. -/
theorem firstVariation [Fintype ι]
    {a h : ι → ℝ → ℝ} {da dh : ι → ℝ} {V : ℝ → ℝ} {t dV : ℝ}
    (c du : ι → E)
    (ha : ∀ i, HasDerivAt (a i) (da i) t)
    (hh : ∀ i, HasDerivAt (h i) (dh i) t)
    (hv : HasDerivAt V dV t)
    (hsupport : ∀ᶠ s in 𝓝 t, 3 * V s = ∑ i, a i s * h i s)
    (hflux : dV = ∑ i, a i t * (dh i - ⟪c i, du i⟫_ℝ)) :
    2 * dV = ∑ i, (da i * h i t + a i t * ⟪c i, du i⟫_ℝ) := by
  have hsum : HasDerivAt (fun s => ∑ i, a i s * h i s)
      (∑ i, (da i * h i t + a i t * dh i)) t :=
    HasDerivAt.fun_sum fun i _ => (ha i).mul (hh i)
  have hthree := (hv.const_mul 3).unique (hsum.congr_of_eventuallyEq hsupport)
  simp only [mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib] at hflux hthree ⊢
  linarith

/-- A moving unit normal has a tangent velocity. -/
theorem unitTangent {u : ℝ → E} {du : E} {t : ℝ}
    (hu : HasDerivAt u du t) (hunit : ∀ᶠ s in 𝓝 t, ‖u s‖ = 1) :
    ⟪u t, du⟫_ℝ = 0 := by
  have hconst : (fun s => ⟪u s, u s⟫_ℝ) =ᶠ[𝓝 t] (fun _ => (1 : ℝ)) := by
    filter_upwards [hunit] with s hs
    simp [hs]
  have h := (hu.inner ℝ hu).unique ((hasDerivAt_const t (1 : ℝ)).congr_of_eventuallyEq hconst)
  rw [real_inner_comm (u t) du] at h
  linarith

/-- Differentiate the area-weighted balance of the normals. -/
theorem balanceRate [Fintype ι]
    {a : ι → ℝ → ℝ} {da : ι → ℝ} {u : ι → ℝ → E} {du : ι → E} {t : ℝ}
    (ha : ∀ i, HasDerivAt (a i) (da i) t)
    (hu : ∀ i, HasDerivAt (u i) (du i) t)
    (hb : ∀ᶠ s in 𝓝 t, ∑ i, a i s • u i s = 0) :
    ∑ i, (da i • u i t + a i t • du i) = 0 := by
  have hsum : HasDerivAt (fun s => ∑ i, a i s • u i s)
      (∑ i, (da i • u i t + a i t • du i)) t := by
    apply HasDerivAt.fun_sum
    intro i _
    rw [add_comm]
    exact (ha i).smul (hu i)
  exact hsum.unique ((hasDerivAt_const t (0 : E)).congr_of_eventuallyEq hb)

/-- If the centroids are projections of a common point, the balanced
first variation depends only on area changes and signed support distances.
The vector equation is the derivative of the area balance. -/
theorem centeredVariation [Fintype ι]
    {a da h r : ι → ℝ} {u du c : ι → E} {x : E} {dV : ℝ}
    (hvar : 2 * dV = ∑ i, (da i * h i + a i * ⟪c i, du i⟫_ℝ))
    (hbalance : ∑ i, (da i • u i + a i • du i) = 0)
    (htangent : ∀ i, ⟪u i, du i⟫_ℝ = 0)
    (hcenter : ∀ i, c i = x + r i • u i)
    (hsigned : ∀ i, h i = ⟪x, u i⟫_ℝ + r i) :
    2 * dV = ∑ i, da i * r i := by
  have hzero := congrArg (fun y => ⟪x, y⟫_ℝ) hbalance
  simp only [inner_sum, inner_add_right, real_inner_smul_right, inner_zero_right] at hzero
  rw [hvar, ← add_zero (∑ i, da i * r i), ← hzero, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hsigned, hcenter, inner_add_left, real_inner_smul_left, htangent]
  ring

/-- The first-order increase when the two splitting faces have centroids
separated in the tilt direction. The remainder includes the corrections
made to other normals. -/
theorem splitImproves {c₁ c₂ v : E} {dV error gap : ℝ}
    (hvar : 2 * dV = ⟪c₁, v⟫_ℝ - ⟪c₂, v⟫_ℝ + error)
    (hgap : gap ≤ ⟪c₁ - c₂, v⟫_ℝ) (herr : |error| < gap) :
    0 < dV := by
  rw [inner_sub_left] at hgap
  linarith [(abs_lt.mp herr).1]

/-- A split satisfying these estimates strictly improves the volume,
even if the family is only continuous at the unsplit endpoint. -/
theorem volumeAfterSplit {V error : ℝ → ℝ} {c₁ c₂ : ℝ → E} {v : E}
    {b gap : ℝ} (hb : 0 < b) (hc : ContinuousOn V (Set.Icc 0 b))
    (hvar : ∀ t ∈ Set.Ioo 0 b,
      2 * deriv V t = ⟪c₁ t, v⟫_ℝ - ⟪c₂ t, v⟫_ℝ + error t)
    (hgap : ∀ t ∈ Set.Ioo 0 b, gap ≤ ⟪c₁ t - c₂ t, v⟫_ℝ)
    (herr : ∀ t ∈ Set.Ioo 0 b, |error t| < gap) :
    V 0 < V b := by
  have mono : StrictMonoOn V (Set.Icc 0 b) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc _ _) hc ?_
    rw [interior_Icc]
    exact fun t ht => splitImproves (hvar t ht) (hgap t ht) (herr t ht)
  exact mono (Set.left_mem_Icc.mpr hb.le) (Set.right_mem_Icc.mpr hb.le) hb

/-- At most one signed offset can be nonpositive. The centroid of each
facet lies strictly inside the supporting half-spaces of all other facets. -/
theorem nonpositiveOffsetUnique {u c : ι → E} {x : E} {r : ι → ℝ}
    (hunit : ∀ i, ‖u i‖ = 1)
    (hcenter : ∀ i, c i = x + r i • u i)
    (hstrict : ∀ i j, i ≠ j → ⟪c i - x, u j⟫_ℝ < r j)
    {i j : ι} (hi : r i ≤ 0) (hj : r j ≤ 0) : i = j := by
  have smallest (k l : ι) (hne : k ≠ l) (hk : r k ≤ 0) : r k < r l := by
    have h := hstrict k l hne
    rw [hcenter, add_sub_cancel_left, real_inner_smul_left] at h
    have hle := real_inner_le_one_of_norm_eq_one (hunit k) (hunit l)
    exact lt_of_le_of_lt (by simpa using mul_le_mul_of_nonpos_left hle hk) h
  by_contra hne
  exact (smallest i j hne hi).not_ge (smallest j i (Ne.symm hne) hj).le

/-- Suppose each area below its upper bound can be increased at unit speed,
holding all other areas fixed to first order. The centered variation formula
then gives twice the right-hand volume derivative as the signed offset.
At a local maximum, at most one area can be below its upper bound. -/
theorem belowUpperBoundUnique {u c : ι → E} {x : E} {a q r : ι → ℝ}
    (hunit : ∀ i, ‖u i‖ = 1)
    (hcenter : ∀ i, c i = x + r i • u i)
    (hstrict : ∀ i j, i ≠ j → ⟪c i - x, u j⟫_ℝ < r j)
    (hpaths : ∀ i, a i < q i → ∃ V : ℝ → ℝ,
      IsLocalMaxOn V (Set.Ici 0) 0 ∧ HasDerivWithinAt V (r i / 2) (Set.Ici 0) 0) :
    {i | a i < q i}.Subsingleton := by
  have right : (1 : ℝ) ∈ posTangentConeAt (Set.Ici 0) 0 := by
    apply mem_posTangentConeAt_of_segment_subset
    exact (convex_Ici (0 : ℝ)).segment_subset (by simp) (by simp)
  have nonpos (k : ι) (hk : a k < q k) : r k ≤ 0 := by
    obtain ⟨V, hmax, hd⟩ := hpaths k hk
    have hv : r k / 2 ≤ 0 := by
      simpa using hmax.hasFDerivWithinAt_nonpos hd.hasFDerivWithinAt right
    linarith
  intro i hi j hj
  exact nonpositiveOffsetUnique hunit hcenter hstrict (nonpos i hi) (nonpos j hj)

/-- When one offset vanishes, reflection in that facet preserves every
other supporting inequality on the original polyhedron. Here the point
and the supporting inequalities are expressed relative to the common center. -/
theorem reflectedSupport {u c : ι → E} {x : E} {r : ι → ℝ}
    (hunit : ∀ i, ‖u i‖ = 1)
    (hcenter : ∀ i, c i = x + r i • u i)
    (hstrict : ∀ i j, i ≠ j → ⟪c i - x, u j⟫_ℝ < r j)
    {i j : ι} (hi : r i = 0) (hne : i ≠ j)
    {y : E} (hy : ∀ k, ⟪y, u k⟫_ℝ ≤ r k) :
    ⟪y - (2 * ⟪y, u i⟫_ℝ) • u i, u j⟫_ℝ ≤ r j := by
  have hj : 0 < r j := lt_of_not_ge fun h =>
    hne (nonpositiveOffsetUnique hunit hcenter hstrict hi.le h)
  have hangle := hstrict j i (Ne.symm hne)
  rw [hcenter, add_sub_cancel_left, real_inner_smul_left, hi,
    real_inner_comm (u i) (u j)] at hangle
  have hneg : ⟪u i, u j⟫_ℝ < 0 := neg_of_mul_neg_right hangle hj.le
  have hside : 2 * ⟪y, u i⟫_ℝ ≤ 0 := by linarith [hy i]
  rw [inner_sub_left, real_inner_smul_left]
  exact (sub_le_self _ (mul_nonneg_of_nonpos_of_nonpos hside hneg.le)).trans (hy j)

end FacetVariation
