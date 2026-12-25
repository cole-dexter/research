import Mathlib

-- Cole Dexter (@cole-dexter) and GPT-6 via Codex

namespace CommonSections

open Set Filter
open scoped Topology

variable {X Z : Type*} [TopologicalSpace X] [TopologicalSpace Z]

/-- Two open continuous maps that can both land in any prescribed nonempty
open set cannot avoid joint membership in a nonmeagre set with the Baire property. -/
theorem meagre_of_incompatible_maps [BaireSpace Z] {s : Set X}
    (hs : BaireMeasurableSet s) {f g : Z → X}
    (hf : Continuous f) (hof : IsOpenMap f) (hg : Continuous g) (hog : IsOpenMap g)
    (near : ∀ U : Set X, IsOpen U → U.Nonempty → ∃ z, f z ∈ U ∧ g z ∈ U)
    (incompat : ∀ z, f z ∈ s → g z ∈ s → False) : IsMeagre s := by
  obtain ⟨U, hU, he⟩ := hs.residualEq_isOpen
  rw [eventuallyEq_set] at he
  have hempty : ¬ U.Nonempty := by
    intro hne
    obtain ⟨z, hz⟩ := near U hU hne
    have hd := dense_of_mem_residual
      (((tendsto_residual_of_isOpenMap hf hof).eventually he).and
        ((tendsto_residual_of_isOpenMap hg hog).eventually he))
    obtain ⟨w, ⟨hwf, hwg⟩, hef, heg⟩ := hd.inter_open_nonempty
      (f ⁻¹' U ∩ g ⁻¹' U) ((hU.preimage hf).inter (hU.preimage hg)) ⟨z, hz⟩
    exact incompat w (hef.mpr hwf) (heg.mpr hwg)
  exact he.mono (fun x hx hxs ↦ hempty ⟨x, hx.mp hxs⟩)

variable {T P Y W : Type*} [TopologicalSpace T] [TopologicalSpace P] [TopologicalSpace W]

/-- One partial graph from the countable decomposition of the difference relation. -/
def graphTest (p : T → P) (y : T → Y) (F : P → P → Option Y) : Set (T × P) :=
  {x | F (p x.1) x.2 = some (y x.1)}

/-- For one parameter coordinate, the space W can be taken to consist of all
pairs of triples with the same parameter and different last coordinates.
Its topology can be finer than the subspace topology. -/
theorem graphTest_meagre [BaireSpace (W × P)] {p : T → P} {y : T → Y}
    {F : P → P → Option Y} (hs : BaireMeasurableSet (graphTest p y F))
    {f g : W → T} (hf : Continuous f) (hof : IsOpenMap f)
    (hg : Continuous g) (hog : IsOpenMap g)
    (near : ∀ U : Set T, IsOpen U → U.Nonempty → ∃ w, f w ∈ U ∧ g w ∈ U)
    (same : ∀ w, p (f w) = p (g w)) (diff : ∀ w, y (f w) ≠ y (g w)) :
    IsMeagre (graphTest p y F) := by
  refine meagre_of_incompatible_maps hs (f := Prod.map f (id : P → P))
    (g := Prod.map g (id : P → P)) (hf.prodMap continuous_id) (hof.prodMap IsOpenMap.id)
    (hg.prodMap continuous_id) (hog.prodMap IsOpenMap.id) ?_ ?_
  · rintro S hS ⟨⟨t, q⟩, h⟩
    obtain ⟨U, V, hU, _, ht, hq, hsub⟩ := isOpen_prod_iff.mp hS t q h
    obtain ⟨w, hwf, hwg⟩ := near U hU ⟨t, ht⟩
    exact ⟨(w, q), hsub ⟨hwf, hq⟩, hsub ⟨hwg, hq⟩⟩
  · rintro ⟨w, q⟩ ha hb
    change F (p (f w)) q = some (y (f w)) at ha
    change F (p (g w)) q = some (y (g w)) at hb
    rw [same w] at ha
    exact diff w (Option.some.inj (ha.symm.trans hb))

/-- The Baire category argument for common sections. The test space T records
two disagreeing parameters and an exceptional point. The functions F enumerate
each symmetric difference. Each space Z i supplies two projections to T, with
equal parameter i and different exceptional points, that can both land in any
given nonempty open subset. Under these hypotheses T must be empty. -/
theorem no_disagreement [BaireSpace (T × P)] [Nonempty P]
    (C : P → Set Y) (p : Bool → T → P) (y : T → Y)
    (h₀ : ∀ t, y t ∉ C (p false t)) (h₁ : ∀ t, y t ∈ C (p true t))
    (F : ℕ → P → P → Option Y)
    (cover : ∀ a b z, (z ∈ C a ∧ z ∉ C b) ∨ (z ∉ C a ∧ z ∈ C b) →
      ∃ j, F j a b = some z)
    (meas : ∀ i j, BaireMeasurableSet (graphTest (p i) y (F j)))
    {Z : Bool → Type*} [∀ i, TopologicalSpace (Z i)] [∀ i, BaireSpace (Z i × P)]
    (f g : ∀ i, Z i → T)
    (hf : ∀ i, Continuous (f i)) (hof : ∀ i, IsOpenMap (f i))
    (hg : ∀ i, Continuous (g i)) (hog : ∀ i, IsOpenMap (g i))
    (near : ∀ i (U : Set T), IsOpen U → U.Nonempty →
      ∃ w, f i w ∈ U ∧ g i w ∈ U)
    (same : ∀ i w, p i (f i w) = p i (g i w))
    (diff : ∀ i w, y (f i w) ≠ y (g i w)) : IsEmpty T := by
  have hm : IsMeagre (⋃ i, ⋃ j, graphTest (p i) y (F j)) :=
    isMeagre_iUnion fun i ↦ isMeagre_iUnion fun j ↦
      graphTest_meagre (meas i j) (hf i) (hof i) (hg i) (hog i) (near i) (same i) (diff i)
  have hall : IsMeagre (Set.univ : Set (T × P)) := by
    apply hm.mono
    rintro ⟨t, q⟩ _
    by_cases h : y t ∈ C q
    · obtain ⟨j, hj⟩ := cover (p false t) q (y t) (.inr ⟨h₀ t, h⟩)
      exact mem_iUnion.mpr ⟨false, mem_iUnion.mpr ⟨j, hj⟩⟩
    · obtain ⟨j, hj⟩ := cover (p true t) q (y t) (.inl ⟨h₁ t, h⟩)
      exact mem_iUnion.mpr ⟨true, mem_iUnion.mpr ⟨j, hj⟩⟩
  obtain ⟨q⟩ := ‹Nonempty P›
  exact ⟨fun t ↦ not_isMeagre_of_isOpen isOpen_univ ⟨(t, q), trivial⟩ hall⟩

end CommonSections
