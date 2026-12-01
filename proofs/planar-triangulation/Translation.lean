/-
Authors: Cole Dexter and GPT 6.2 Astra (Codex).
Source problem: https://arxiv.org/abs/1812.04117, Conjecture 1.
Verification and scope: see the README in this directory.
-/
import Mathlib

/-! Interior transport and a cardinality bound for finite planar Minkowski sums. -/

namespace PlanarSumInterior

open Set
open scoped Pointwise

abbrev Plane := ℝ × ℝ

/-- Translation by an element of the second set moves the interior of the first hull
into the interior of the hull of the sumset. -/
theorem add_mem_interior_hull {A B : Set Plane} {a b : Plane}
    (ha : a ∈ interior (convexHull ℝ A)) (hb : b ∈ B) :
    a + b ∈ interior (convexHull ℝ (Set.image2 (· + ·) A B)) := by
  change a + b ∈ interior (convexHull ℝ (A + B))
  rw [convexHull_add]
  apply subset_interior_add_left
  exact Set.mem_image2_of_mem ha (subset_convexHull ℝ B hb)

/-- Every sum of an occupied interior point with a point from the other set is an
occupied interior point of the sumset. Row subsets may be used for X and Y. -/
theorem interior_pair_sums_subset {A B X Y : Set Plane}
    (hX : X ⊆ A ∩ interior (convexHull ℝ A)) (hY : Y ⊆ B) :
    Set.image2 (· + ·) X Y ⊆
      Set.image2 (· + ·) A B ∩ interior (convexHull ℝ (Set.image2 (· + ·) A B)) := by
  apply Set.image2_subset_iff.mpr
  intro a ha b hb
  exact ⟨Set.mem_image2_of_mem (hX ha).1 (hY hb), add_mem_interior_hull (hX ha).2 (hY hb)⟩

private theorem finite_sumset_bound {X Y : Set Plane}
    (hX : X.Finite) (hY : Y.Finite) (nX : X.Nonempty) (nY : Y.Nonempty) :
    X.ncard + Y.ncard - 1 ≤ (Set.image2 (· + ·) X Y).ncard := by
  classical
  have e : (↑(hX.toFinset + hY.toFinset) : Set Plane) = Set.image2 (· + ·) X Y := by
    rw [Finset.coe_add, Set.Finite.coe_toFinset, Set.Finite.coe_toFinset]
    rfl
  rw [← e, Set.ncard_coe_finset, Set.ncard_eq_toFinset_card X hX,
    Set.ncard_eq_toFinset_card Y hY]
  apply cauchy_davenport_of_isAddTorsionFree
  · simpa using nX
  · simpa using nY

/-- Nonempty row subsets X and Y contribute at least |X|+|Y|−1 occupied interior
points of the sumset if all points of X are interior to the first hull. -/
theorem interior_pair_card_lower {A B X Y : Set Plane}
    (hA : A.Finite) (hB : B.Finite) (hX : X ⊆ A ∩ interior (convexHull ℝ A))
    (hY : Y ⊆ B) (nX : X.Nonempty) (nY : Y.Nonempty) :
    X.ncard + Y.ncard - 1 ≤
      (Set.image2 (· + ·) A B ∩ interior (convexHull ℝ (Set.image2 (· + ·) A B))).ncard := by
  apply (finite_sumset_bound (hA.subset (hX.trans Set.inter_subset_left)) (hB.subset hY) nX nY).trans
  exact Set.ncard_le_ncard (interior_pair_sums_subset hX hY)
    ((hA.image2 _ hB).subset Set.inter_subset_left)

/-- The same lower bound holds inside the *specified output row* when the input
sets lie at heights r and s. This permits summation across distinct output heights. -/
theorem interior_row_card_lower {A B X Y : Set Plane} {r s : ℝ}
    (hA : A.Finite) (hB : B.Finite) (hX : X ⊆ A ∩ interior (convexHull ℝ A))
    (hY : Y ⊆ B) (nX : X.Nonempty) (nY : Y.Nonempty)
    (rX : ∀ p ∈ X, p.2 = r) (rY : ∀ p ∈ Y, p.2 = s) :
    X.ncard + Y.ncard - 1 ≤
      ((Set.image2 (· + ·) A B ∩ interior (convexHull ℝ (Set.image2 (· + ·) A B))) ∩
        {p : Plane | p.2 = r + s}).ncard := by
  apply (finite_sumset_bound (hA.subset (hX.trans Set.inter_subset_left)) (hB.subset hY) nX nY).trans
  apply Set.ncard_le_ncard _ ((hA.image2 _ hB).subset
    (Set.inter_subset_left.trans Set.inter_subset_left))
  apply Set.image2_subset_iff.mpr
  intro a ha b hb
  refine ⟨(interior_pair_sums_subset hX hY) (Set.mem_image2_of_mem ha hb), ?_⟩
  change a.2 + b.2 = r + s
  rw [rX a ha, rY b hb]

end PlanarSumInterior

#print axioms PlanarSumInterior.interior_row_card_lower
