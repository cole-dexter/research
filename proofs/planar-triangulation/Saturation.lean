/-
Authors: Cole Dexter and GPT 6.2 Astra (Codex).
Source problem: https://arxiv.org/abs/1812.04117, Conjecture 1.
Verification and scope: see the README in this directory.
-/
import Mathlib

/-! Fixed-sumset completion for the discrete planar Brunn–Minkowski problem. -/
namespace MinkowskiCompletion

section Algebra
variable {G : Type*} [AddCommGroup G]

/-- All translates of `S` lying inside `C`, parametrized by the translation vector. -/
def erosion (C S : Set G) : Set G := {x | ∀ s ∈ S, x + s ∈ C}

/-- Residuation of the pointwise sum against containment in `C`. -/
theorem sum_subset_iff {A B C : Set G} :
    Set.image2 (· + ·) A B ⊆ C ↔ A ⊆ erosion C B := by
  constructor
  · intro h a ha b hb
    exact h ⟨a, ha, b, hb, rfl⟩
  · rintro h _ ⟨a, ha, b, hb, rfl⟩
    exact h ha b hb

theorem galois {A B C : Set G} : A ⊆ erosion C B ↔ B ⊆ erosion C A := by
  constructor <;> intro h b hb a ha <;> simpa only [add_comm] using h ha b hb

theorem erosion_antitone (C : Set G) : Antitone (erosion C) := by
  intro A B hab x hx a ha
  exact hx a (hab ha)

theorem subset_double_erosion (C A : Set G) : A ⊆ erosion C (erosion C A) :=
  galois.mpr Set.Subset.rfl

theorem triple_erosion (C A : Set G) : erosion C (erosion C (erosion C A)) = erosion C A :=
  Set.Subset.antisymm (erosion_antitone C (subset_double_erosion C A))
    (subset_double_erosion C (erosion C A))

theorem fixed_sumset {A B C : Set G} (hsum : Set.image2 (· + ·) A B = C) :
    Set.image2 (· + ·) (erosion C B) B = C := by
  subst C
  apply Set.Subset.antisymm (sum_subset_iff.mpr Set.Subset.rfl)
  have ha : A ⊆ erosion (Set.image2 (· + ·) A B) B := sum_subset_iff.mp Set.Subset.rfl
  rintro _ ⟨a, ha', b, hb, rfl⟩
  exact ⟨a, ha ha', b, hb, rfl⟩

theorem swap_sumset (A B : Set G) : Set.image2 (· + ·) A B = Set.image2 (· + ·) B A := by
  ext x
  constructor <;> rintro ⟨a, ha, b, hb, rfl⟩ <;> exact ⟨b, hb, a, ha, add_comm ..⟩

/-- The two successive enlargements give an exact factorization by mutual erosions. -/
theorem complete {A B C : Set G} (hsum : Set.image2 (· + ·) A B = C) :
    let A' := erosion C B
    let B' := erosion C A'
    A ⊆ A' ∧ B ⊆ B' ∧ Set.image2 (· + ·) A' B' = C ∧ erosion C B' = A' := by
  dsimp only
  have hAB := fixed_sumset hsum
  have hBA := (swap_sumset _ _).trans hAB
  exact ⟨sum_subset_iff.mp hsum.subset, subset_double_erosion C B,
    (swap_sumset _ _).trans (fixed_sumset hBA), triple_erosion C B⟩

/-- A mutually saturated pair is maximal in the product inclusion order. -/
theorem maximal_of_mutual {A B C U V : Set G} (hA : erosion C B = A) (hB : erosion C A = B)
    (hAU : A ⊆ U) (hBV : B ⊆ V) (hUV : Set.image2 (· + ·) U V ⊆ C) : U = A ∧ V = B := by
  have hU := sum_subset_iff.mp hUV
  have hV := galois.mp hU
  exact ⟨Set.Subset.antisymm (hA ▸ hU.trans (erosion_antitone C hBV)) hAU,
    Set.Subset.antisymm (hB ▸ hV.trans (erosion_antitone C hAU)) hBV⟩

theorem finite_erosion {C S : Set G} (hc : C.Finite) (hs : S.Nonempty) : (erosion C S).Finite := by
  obtain ⟨s, hs⟩ := hs
  apply (hc.image (fun z => z - s)).subset
  intro x hx
  exact ⟨x + s, hx s hs, add_sub_cancel_right x s⟩

end Algebra

section Geometry
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A translated copy of the same finite nonempty summand can only be added at a point
    in the original convex hull. A functional separating `x` from that hull would
    increase the support value of the sumset. -/
theorem erosion_subset_convexHull {A B : Set E} (ha : A.Finite) (hb : B.Finite) (hne : B.Nonempty) :
    erosion (Set.image2 (· + ·) A B) B ⊆ convexHull ℝ A := by
  intro x hx
  by_contra hsep
  obtain ⟨f, r, hA, hxr⟩ := geometric_hahn_banach_closed_point
    (convex_convexHull ℝ A) (ha.isClosed_convexHull ℝ) hsep
  obtain ⟨b, hB, hmax⟩ := Set.exists_max_image B (fun u => f u) hb hne
  obtain ⟨a, ha', b', hb', hEq⟩ := hx b hB
  have hstrict : f a < f x := (hA a (subset_convexHull ℝ A ha')).trans hxr
  have hlt := add_lt_add_of_lt_of_le hstrict (hmax b' hb')
  have heq := congrArg f hEq
  simp only [map_add] at heq
  exact hlt.ne heq

theorem convexHull_erosion {A B C : Set E} (ha : A.Finite) (hb : B.Finite) (hne : B.Nonempty)
    (hsum : Set.image2 (· + ·) A B = C) : convexHull ℝ (erosion C B) = convexHull ℝ A := by
  subst C
  exact Set.Subset.antisymm (convexHull_min (erosion_subset_convexHull ha hb hne) (convex_convexHull ℝ A))
    (convexHull_mono (sum_subset_iff.mp Set.Subset.rfl))

/-- Finite nonempty sets admit a mutually saturated extension at the same sumset,
    with the convex hull of each factor unchanged. -/
theorem complete_finite_convex {A B C : Set E} (ha : A.Finite) (hb : B.Finite)
    (hane : A.Nonempty) (hbne : B.Nonempty) (hsum : Set.image2 (· + ·) A B = C) :
    let A' := erosion C B
    let B' := erosion C A'
    A ⊆ A' ∧ B ⊆ B' ∧ A'.Finite ∧ B'.Finite ∧ Set.image2 (· + ·) A' B' = C ∧
      erosion C B' = A' ∧ convexHull ℝ A' = convexHull ℝ A ∧ convexHull ℝ B' = convexHull ℝ B := by
  dsimp only
  obtain ⟨ha', hb', hfixed, htriple⟩ := complete hsum
  have hc : C.Finite := hsum ▸ Set.Finite.image2 (· + ·) ha hb
  have ha'fin := finite_erosion hc hbne
  have ha'ne := hane.mono ha'
  have hfixed' := (swap_sumset B (erosion C B)).trans (fixed_sumset hsum)
  exact ⟨ha', hb', ha'fin, finite_erosion hc ha'ne, hfixed, htriple,
    convexHull_erosion ha hb hbne hsum, convexHull_erosion hb ha'fin ha'ne hfixed'⟩

end Geometry

end MinkowskiCompletion

namespace OMA.S_arxiv_1812_04117

noncomputable def tr (A : Set (ℝ × ℝ)) : ℝ :=
  2 * ((A ∩ interior (convexHull ℝ A)).ncard : ℝ)
    + ((A ∩ frontier (convexHull ℝ A)).ncard : ℝ) - 2

/-- An interior point contributes twice and each other point contributes once. -/
theorem tr_eq_ncard_add_interior {A : Set (ℝ × ℝ)} (hA : A.Finite) :
    tr A = (A.ncard : ℝ) + ((A ∩ interior (convexHull ℝ A)).ncard : ℝ) - 2 := by
  have part : (A ∩ interior (convexHull ℝ A)) ∪ (A ∩ frontier (convexHull ℝ A)) = A := by
    rw [← Set.inter_union_distrib_left, ← closure_eq_interior_union_frontier]
    exact Set.inter_eq_self_of_subset_left ((subset_convexHull ℝ A).trans subset_closure)
  have card := Set.ncard_union_eq
    (disjoint_interior_frontier.mono
      (Set.inter_subset_right (s := A)) (Set.inter_subset_right (s := A)))
    (hA.inter_of_left (interior (convexHull ℝ A))) (hA.inter_of_left (frontier (convexHull ℝ A)))
  rw [part] at card
  have cardR : (A.ncard : ℝ) = ((A ∩ interior (convexHull ℝ A)).ncard : ℝ) +
      ((A ∩ frontier (convexHull ℝ A)).ncard : ℝ) := by exact_mod_cast card
  unfold tr
  linarith

/-- The triangulation count is monotone under every finite enlargement. -/
theorem tr_mono {A A' : Set (ℝ × ℝ)} (sub : A ⊆ A') (hA' : A'.Finite) : tr A ≤ tr A' := by
  rw [tr_eq_ncard_add_interior (hA'.subset sub), tr_eq_ncard_add_interior hA']
  have hcard : (A.ncard : ℝ) ≤ (A'.ncard : ℝ) := by exact_mod_cast Set.ncard_le_ncard sub hA'
  have hint : ((A ∩ interior (convexHull ℝ A)).ncard : ℝ) ≤
      ((A' ∩ interior (convexHull ℝ A')).ncard : ℝ) := by
    exact_mod_cast Set.ncard_le_ncard (Set.inter_subset_inter sub (interior_mono (convexHull_mono sub)))
      (hA'.inter_of_left _)
  linarith

/-- The original inequality is equivalent to its restriction to mutually saturated
    pairs, where neither summand admits a new point at fixed sumset. -/
theorem inequality_iff_mutually_saturated :
    (∀ A B : Set (ℝ × ℝ), A.Finite → B.Finite → ¬ Collinear ℝ A → ¬ Collinear ℝ B →
      Real.sqrt (tr A) + Real.sqrt (tr B) ≤ Real.sqrt (tr (Set.image2 (· + ·) A B))) ↔
    (∀ A B : Set (ℝ × ℝ), A.Finite → B.Finite → ¬ Collinear ℝ A → ¬ Collinear ℝ B →
      MinkowskiCompletion.erosion (Set.image2 (· + ·) A B) B = A →
      MinkowskiCompletion.erosion (Set.image2 (· + ·) A B) A = B →
      Real.sqrt (tr A) + Real.sqrt (tr B) ≤ Real.sqrt (tr (Set.image2 (· + ·) A B))) := by
  constructor
  · intro all A B hA hB nA nB _ _
    exact all A B hA hB nA nB
  intro restricted A B hA hB nA nB
  have neA : A.Nonempty := Set.nonempty_iff_ne_empty.mpr (fun e => nA (e ▸ collinear_empty ℝ _))
  have neB : B.Nonempty := Set.nonempty_iff_ne_empty.mpr (fun e => nB (e ▸ collinear_empty ℝ _))
  let C := Set.image2 (· + ·) A B
  let A' := MinkowskiCompletion.erosion C B
  let B' := MinkowskiCompletion.erosion C A'
  obtain ⟨ha, hb, eq, ea⟩ := MinkowskiCompletion.complete (C := C) (A := A) (B := B) rfl
  have hC : C.Finite := Set.Finite.image2 (· + ·) hA hB
  have fa : A'.Finite := MinkowskiCompletion.finite_erosion hC neB
  have fb : B'.Finite := MinkowskiCompletion.finite_erosion hC (neA.mono ha)
  have bound := restricted A' B' fa fb (fun c => nA (c.subset ha)) (fun c => nB (c.subset hb))
      (by rw [eq]; exact ea) (by rw [eq])
  rw [eq] at bound
  exact (add_le_add (Real.sqrt_le_sqrt (tr_mono ha fa)) (Real.sqrt_le_sqrt (tr_mono hb fb))).trans bound

#print axioms inequality_iff_mutually_saturated

end OMA.S_arxiv_1812_04117
