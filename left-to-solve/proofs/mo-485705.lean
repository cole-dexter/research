import Mathlib

/-!
# When do dense fitted sublocales satisfy condition (I)?

Cole Dexter (@cole-dexter) and GPT-6 via Codex

Source: https://mathoverflow.net/questions/485705
The three starting definitions and the statement of fitted are adapted
from @marcusbuffett, lefttosolve2/open-math-agents PR 157892, Apache 2.0.
The fixed-point characterization is due to Mamuka Jibladze in the
discussion of that question. The classification and interval counterexample
below address the additional condition (I).
-/

open Set TopologicalSpace Topology

namespace FittedSublocales

universe u

def openNucleus {L : Type u} [Order.Frame L] (c : L) : Nucleus L where
  toFun a := c ⇨ a
  map_inf' := himp_inf_distrib c
  idempotent' a := (himp_idem (a := a) (b := c)).le
  le_apply' _ := le_himp

def frameFilter {L : Type u} [Order.Frame L] (F : Set L) : Prop :=
  ⊤ ∈ F ∧ (∀ ⦃a b⦄, a ∈ F → a ≤ b → b ∈ F) ∧
    (∀ ⦃a b⦄, a ∈ F → b ∈ F → a ⊓ b ∈ F)

def prenucleus {L : Type u} [Order.Frame L] (F : Set L) (a : L) : L :=
  sSup {b | ∃ c ∈ F, b ⊓ c ≤ a}

section

variable {L : Type u} [Order.Frame L]

/-- Joins of nuclei correspond to intersections of the fixed sets. -/
private lemma join_fixed {ι : Type u} (f : ι → Nucleus L) (a : L) :
    (⨆ i, f i) a = a ↔ ∀ i, f i a = a := by
  simp only [← Nucleus.mem_range]
  constructor
  · exact fun ha i => Nucleus.range_subset_range.mpr (le_iSup f i) ha
  · let S : Sublocale L := {
      carrier := {x | ∀ i, x ∈ (f i).toSublocale}
      sInf_mem' := fun _ h i => (f i).toSublocale.sInf_mem fun _ hx => h hx i
      himp_mem' := fun _ _ h i => (f i).toSublocale.himp_mem (h i) }
    have h : (⨆ i, f i) ≤ S.toNucleus := by
      apply iSup_le
      intro i
      rw [← Nucleus.range_subset_range, Sublocale.range_toNucleus]
      exact fun _ hx => hx i
    intro ha
    apply Nucleus.range_subset_range.mpr h
    rw [Sublocale.range_toNucleus]
    exact ha

private lemma fixed_iff (F : Set L) (hF : frameFilter F) (a : L) :
    prenucleus F a = a ↔ ∀ c ∈ F, c ⇨ a = a := by
  constructor
  · intro h c hc
    exact (le_trans (le_sSup (s := {b | ∃ d ∈ F, b ⊓ d ≤ a})
      (show c ⇨ a ∈ _ from ⟨c, hc, himp_inf_le⟩)) h.le).antisymm le_himp
  · intro h
    refine le_antisymm (sSup_le ?_) (le_sSup ⟨⊤, hF.1, inf_le_left⟩)
    rintro b ⟨c, hc, hbc⟩
    exact (le_himp_iff.mpr hbc).trans_eq (h c hc)

private lemma canonical_fixed (j : Nucleus L) (a : L) :
    (⨆ c : {c : L // j c = ⊤}, openNucleus c.val) a = a ↔
      ∀ c, j c = ⊤ → c ⇨ a = a := by
  rw [join_fixed]
  exact ⟨fun h c hc => h ⟨c, hc⟩, fun h c => h c.val c.property⟩

theorem fitted :
    ∀ {L : Type u} [Order.Frame L] (j : Nucleus L),
      ((∃ F : Set L, frameFilter F ∧ ∀ a, j a = a ↔ prenucleus F a = a) ↔
        j = ⨆ c : {c : L // j c = ⊤}, openNucleus c.val) ∧
      (∀ F : Set L, frameFilter F → (∀ a, j a = a ↔ prenucleus F a = a) →
        (j ⊥ = ⊥ ↔ ∀ c ∈ F, c ⇨ ⊥ = ⊥)) := by
  intro L _ j
  constructor
  · constructor
    · rintro ⟨F, hF, hj⟩
      have hfix (a : L) : j a = a ↔ ∀ c, j c = ⊤ → c ⇨ a = a := by
        constructor
        · intro ha c hc
          have h : j ((c ⇨ a) ⊓ c) ≤ j a := j.monotone himp_inf_le
          rw [Nucleus.map_inf, hc, inf_top_eq, ha] at h
          exact (j.le_apply.trans h).antisymm le_himp
        · intro h
          rw [hj, fixed_iff F hF]
          intro c hc
          have e := (fixed_iff F hF (j c)).mp ((hj (j c)).mp (j.idempotent c)) c hc
          exact h c (e.symm.trans (himp_eq_top_iff.mpr j.le_apply))
      have ranges : Set.range j =
          Set.range ((⨆ c : {c : L // j c = ⊤}, openNucleus c.val) : Nucleus L) := by
        ext a
        rw [Nucleus.mem_range, Nucleus.mem_range, canonical_fixed, hfix]
      exact le_antisymm (Nucleus.range_subset_range.mp ranges.ge)
        (Nucleus.range_subset_range.mp ranges.le)
    · intro hj
      have hF : frameFilter {c | j c = ⊤} := by
        refine ⟨map_top j, fun _ _ ha hab => top_unique (ha.ge.trans (j.monotone hab)), ?_⟩
        intro a b ha hb
        change j (a ⊓ b) = ⊤
        rw [Nucleus.map_inf, show j a = ⊤ from ha, show j b = ⊤ from hb, inf_top_eq]
      refine ⟨_, hF, fun a => ?_⟩
      rw [fixed_iff _ hF]
      simp only [Set.mem_ofPred_eq]
      rw [← canonical_fixed j a, ← hj]
  · intro F hF hj
    exact (hj ⊥).trans (fixed_iff F hF ⊥)

end

/-- A finite filter has a least element. Its open nucleus has exactly the
prescribed fixed points, so that one element works simultaneously for all opens. -/
private lemma finite_filter_open {L : Type*} [Order.Frame L]
    (F : Set L) (j : Nucleus L) (hF : frameFilter F) (hfin : F.Finite)
    (hfix : ∀ a, j a = a ↔ prenucleus F a = a) :
    ∃ c ∈ F, j c = ⊤ ∧ ∀ a, j a ⊓ c ≤ a := by
  classical
  let c := hfin.toFinset.inf id
  have hc : c ∈ F := Finset.inf_mem F hF.1 (fun _ hx _ hy => hF.2.2 hx hy)
    hfin.toFinset id (fun _ hx => hfin.mem_toFinset.mp hx)
  have least {d : L} (hd : d ∈ F) : c ≤ d :=
    Finset.inf_le (f := id) (hfin.mem_toFinset.mpr hd)
  refine ⟨c, hc, top_unique ?_, ?_⟩
  · have hj := (hfix (j c)).mp (j.idempotent c)
    exact (le_sSup (s := {b | ∃ d ∈ F, b ⊓ d ≤ j c})
      ⟨c, hc, inf_le_right.trans j.le_apply⟩).trans_eq hj
  · intro a
    have hem : j (c ⇨ a) = c ⇨ a := by
      apply (hfix _).mpr
      refine le_antisymm (sSup_le ?_) (le_sSup ⟨⊤, hF.1, inf_le_left⟩)
      rintro b ⟨d, hd, hbd⟩
      exact (le_himp_iff.mpr ((inf_le_inf_left b (least hd)).trans hbd)).trans_eq himp_idem
    exact le_himp_iff.mp ((j.monotone le_himp).trans_eq hem)

/-- In a space with finitely many nonisolated points, every dense fitted
nucleus satisfies condition (I). No separation hypothesis is needed. -/
theorem finite_derived {X : Type*} [TopologicalSpace X]
    (hfin : {x : X | Filter.NeBot (𝓝[≠] x)}.Finite)
    (F : Set (Opens X)) (j : Nucleus (Opens X)) (hF : frameFilter F)
    (hfix : ∀ a, j a = a ↔ prenucleus F a = a) (hd : j ⊥ = ⊥) :
    ∀ a, ∃ c, j c = ⊤ ∧ j a ⊓ c ≤ a := by
  have hsmall : F.Finite := by
    refine Set.Finite.of_injOn (f := fun d : Opens X => (d : Set X)ᶜ) ?_ ?_ hfin.powerset
    · intro d hdF x hxd
      change Filter.NeBot (𝓝[≠] x)
      by_contra hx
      let b : Opens X := ⟨{x}, (isOpen_singleton_iff_punctured_nhds x).mpr
        (Filter.not_neBot.mp hx)⟩
      have hb : b ⊓ d ≤ ⊥ := by
        intro y hy
        have e : y = x := Set.mem_singleton_iff.mp hy.1
        exact (hxd (e ▸ hy.2)).elim
      have hbot : b ≤ ⊥ := (le_sSup (s := {u | ∃ v ∈ F, u ⊓ v ≤ ⊥})
        ⟨d, hdF, hb⟩).trans_eq ((hfix ⊥).mp hd)
      exact Opens.mem_bot.mp (hbot (show x ∈ b from Set.mem_singleton x))
    · intro c _ d _ he
      exact Opens.ext (compl_injective he)
  obtain ⟨c, _, hc, hca⟩ := finite_filter_open F j hF hsmall hfix
  exact fun a => ⟨c, hc, hca a⟩

section

variable {X : Type*} [TopologicalSpace X]

private def adjoining (Y : Set X) : Nucleus (Opens X) where
  toFun a := Opens.interior ((a : Set X) ∪ Y)
  map_inf' a b := by
    apply Opens.ext
    simp only [Opens.coe_interior, Opens.coe_inf, inter_union_distrib_right, interior_inter]
  idempotent' a := by
    exact Opens.gc.monotone_u (union_subset (Opens.gc.l_u_le _) subset_union_right)
  le_apply' a := (Opens.gc _ _).mp subset_union_left

theorem conditionI_counterexample [T1Space X]
    (x : X) (Y : Set X) (hx : x ∉ Y) (hcl : x ∈ closure Y)
    (hiso : ∀ y ∈ Y, ∃ U : Opens X, y ∈ U ∧ x ∉ U ∧ ∀ z ∈ Y, z ∈ U → z = y)
    (hperf : ∀ y ∈ Y, Filter.NeBot (𝓝[≠] y)) :
    ∃ (F : Set (Opens X)) (j : Nucleus (Opens X)),
      frameFilter F ∧ (∀ a, j a = prenucleus F a) ∧ j ⊥ = ⊥ ∧
      ∃ a, ∀ c, j c = ⊤ → ¬ j a ⊓ c ≤ a := by
  let F : Set (Opens X) := {c | ∀ z, z ∉ Y → z ∈ c}
  let j := adjoining Y
  have hF : frameFilter F :=
    ⟨fun _ _ => trivial, fun _ _ h hle z hz => hle (h z hz),
      fun _ _ h k z hz => ⟨h z hz, k z hz⟩⟩
  have subset (a : Opens X) : (j a : Set X) ⊆ (a : Set X) ∪ Y := interior_subset
  refine ⟨F, j, hF, ?_, ?_, ?_⟩
  · intro a
    apply le_antisymm
    · intro y hy
      apply Opens.mem_sSup.mpr
      rcases subset a hy with ha | hY
      · exact ⟨a, ⟨⊤, hF.1, inf_le_left⟩, ha⟩
      · obtain ⟨U, hyU, _, hU⟩ := hiso y hY
        let c : Opens X := ⟨{y}ᶜ, isClosed_singleton.isOpen_compl⟩
        have hc : c ∈ F := fun z hz he => hz ((show z = y from he).symm ▸ hY)
        refine ⟨U ⊓ j a, ⟨c, hc, ?_⟩, hyU, hy⟩
        rintro z ⟨⟨hzU, hzj⟩, hzc⟩
        exact (subset a hzj).resolve_right fun hz => hzc (hU z hz hzU)
    · apply sSup_le
      rintro b ⟨c, hc, hbc⟩
      apply (Opens.gc _ _).mp
      intro z hz
      by_cases hzY : z ∈ Y
      · exact Or.inr hzY
      · exact Or.inl (hbc ⟨hz, hc z hzY⟩)
  · apply le_bot_iff.mp
    intro y hy
    have sub : (j ⊥ : Set X) ⊆ Y := fun _ h => (subset ⊥ h).resolve_left id
    obtain ⟨U, hyU, _, hU⟩ := hiso y (sub hy)
    have := hperf y (sub hy)
    have hsing : ((U ⊓ j ⊥ : Opens X) : Set X) = {y} := by
      exact subset_antisymm (fun z hz => hU z (sub hz.2) hz.1)
        (singleton_subset_iff.mpr ⟨hyU, hy⟩)
    exact (not_isOpen_singleton y (hsing ▸ (U ⊓ j ⊥).isOpen)).elim
  · let a := Opens.interior (insert x Y)ᶜ
    refine ⟨a, ?_⟩
    intro c hc hle
    have hxc : x ∈ c := (subset c (show x ∈ j c by rw [hc]; trivial)).resolve_right hx
    obtain ⟨y, hyc, hyY⟩ := (mem_closure_iff.mp hcl) c c.isOpen hxc
    obtain ⟨U, hyU, hxU, hU⟩ := hiso y hyY
    let b : Opens X := ⟨{y}ᶜ, isClosed_singleton.isOpen_compl⟩
    have hba : U ⊓ b ≤ a := by
      apply (Opens.gc _ _).mp
      rintro z ⟨hzU, hzb⟩ (rfl | hzY)
      · exact hxU hzU
      · exact hzb (hU z hzY hzU)
    have hja : U ≤ j a := by
      apply (Opens.gc _ _).mp
      intro z hz
      by_cases h : z = y
      · exact Or.inr (h.symm ▸ hyY)
      · exact Or.inl (hba ⟨hz, h⟩)
    have hya : y ∈ a := hle ⟨hja hyU, hyc⟩
    exact interior_subset hya (Or.inr hyY)

end

/-- Compactness supplies an accumulation point off the chosen discrete set. -/
theorem discrete_accumulation {X : Type*} [TopologicalSpace X] [T2Space X]
    [CompactSpace X] (D : Set X) (hD : D.Infinite) :
    ∃ (x : X) (Y : Set X), x ∉ Y ∧ x ∈ closure Y ∧
      (∀ y ∈ Y, ∃ U : Opens X, y ∈ U ∧ x ∉ U ∧ ∀ z ∈ Y, z ∈ U → z = y) ∧ Y ⊆ D := by
  let : Infinite D := hD.to_subtype
  obtain ⟨f, hf⟩ := exists_topology_isEmbedding_nat D
  let g : ℕ → X := fun n => f n
  have hg : IsEmbedding g := IsEmbedding.subtypeVal.comp hf
  have hinf := infinite_range_of_injective hg.injective
  have hd : DiscreteTopology (range g) := hg.toHomeomorph.symm.isEmbedding.discreteTopology
  obtain ⟨x, hacc⟩ := hinf.exists_accPt_principal
  have hx : x ∉ range g := fun hx =>
    hacc.ne (discreteTopology_subtype_iff.mp hd x hx)
  have hcl : x ∈ closure (range g) := by
    apply mem_closure_iff.mpr
    intro U hU hxU
    obtain ⟨y, hy, -⟩ := accPt_iff_nhds.mp hacc U (hU.mem_nhds hxU)
    exact ⟨y, hy⟩
  refine ⟨x, range g, hx, hcl, ?_, range_subset_iff.mpr fun n => (f n).property⟩
  intro y hy
  obtain ⟨V, hV, heq⟩ := discreteTopology_subtype_iff'.mp hd y hy
  have hyV : y ∈ V ∩ range g := by rw [heq]; exact mem_singleton _
  refine ⟨⟨V \ {x}, hV.sdiff isClosed_singleton⟩, ⟨hyV.1, ?_⟩, ?_, ?_⟩
  · rintro (rfl : y = x)
    exact hx hy
  · exact fun h => h.2 rfl
  · intro z hz h
    have hzV : z ∈ V ∩ range g := ⟨h.1, hz⟩
    rwa [heq, mem_singleton_iff] at hzV

/-- The proposed condition for a given nucleus. -/
def conditionI {L : Type*} [Order.Frame L] (j : Nucleus L) : Prop :=
  ∀ a, ∃ c, j c = ⊤ ∧ j a ⊓ c ≤ a

/-- Condition (I) says the family of canonical open nuclei attains j
at every argument. This also suffices for fittedness. -/
theorem attainment {L : Type*} [Order.Frame L] (j : Nucleus L) :
    conditionI j ↔ ∀ a, ∃ c, j c = ⊤ ∧ j a = openNucleus c a := by
  constructor
  · intro h a
    obtain ⟨c, hc, ha⟩ := h a
    refine ⟨c, hc, (le_himp_iff.mpr ha).antisymm ?_⟩
    have hb : j ((c ⇨ a) ⊓ c) ≤ j a := j.monotone himp_inf_le
    rw [Nucleus.map_inf, hc, inf_top_eq] at hb
    exact j.le_apply.trans hb
  · intro h a
    obtain ⟨c, hc, ha⟩ := h a
    exact ⟨c, hc, le_himp_iff.mp ha.le⟩

theorem fitted_of_conditionI {L : Type*} [Order.Frame L] (j : Nucleus L)
    (h : conditionI j) :
    ∃ F, frameFilter F ∧ ∀ a, j a = a ↔ prenucleus F a = a := by
  apply (fitted j).1.mpr
  let f := fun c : {c : L // j c = ⊤} => openNucleus c.val
  apply le_antisymm
  · intro a
    obtain ⟨c, hc, ha⟩ := (attainment j).mp h a
    exact ha.le.trans (le_iSup f ⟨c, hc⟩ a)
  · apply iSup_le
    intro c a
    have hb : j ((c.val ⇨ a) ⊓ c.val) ≤ j a := j.monotone himp_inf_le
    rw [Nucleus.map_inf, c.property, inf_top_eq] at hb
    exact j.le_apply.trans hb

/-- Classification for all compact Hausdorff spaces, without metrizability. -/
theorem classification (X : Type*) [TopologicalSpace X] [T2Space X] [CompactSpace X] :
    (∀ (F : Set (Opens X)) (j : Nucleus (Opens X)), frameFilter F →
      (∀ a, j a = a ↔ prenucleus F a = a) → j ⊥ = ⊥ → conditionI j) ↔
      {x : X | Filter.NeBot (𝓝[≠] x)}.Finite := by
  constructor
  · intro h
    by_contra hinf
    obtain ⟨x, Y, hx, hcl, hiso, hsub⟩ := discrete_accumulation _ hinf
    obtain ⟨F, j, hF, he, hd, a, hbad⟩ :=
      conditionI_counterexample x Y hx hcl hiso (fun _ hy => hsub hy)
    obtain ⟨c, hc, ha⟩ := h F j hF (fun a => by rw [he a]) hd a
    exact hbad c hc ha
  · exact fun hfin F j => finite_derived hfin F j

/-- The counterexample can be taken on the compact real unit interval.
Its prenucleus is already idempotent. -/
theorem interval_counterexample :
    ∃ (F : Set (Opens unitInterval)) (j : Nucleus (Opens unitInterval)),
      frameFilter F ∧ (∀ a, j a = prenucleus F a) ∧ j ⊥ = ⊥ ∧ ¬ conditionI j := by
  let : Infinite unitInterval := (Set.Icc_infinite (zero_lt_one : (0 : ℝ) < 1)).to_subtype
  obtain ⟨x, Y, hx, hcl, hiso, -⟩ :=
    discrete_accumulation (Set.univ : Set unitInterval) Set.infinite_univ
  obtain ⟨F, j, hF, he, hd, a, hbad⟩ :=
    conditionI_counterexample x Y hx hcl hiso (fun _ _ => inferInstance)
  refine ⟨F, j, hF, he, hd, ?_⟩
  intro h
  obtain ⟨c, hc, ha⟩ := h a
  exact hbad c hc ha

end FittedSublocales
