import FlipCore
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Lifting a label-changing blue graph to a two-color flip graph

Co-authors and owners: Cole Dexter (@cole-dexter) and GPT 6.2 Astra.

On each of two sides there are `k` disjoint copies of the same blue graph.
Its vertices carry a label and a slot. For each label separately, draw `r`
cyclic matchings between the two sides using all pairs (copy, slot).
-/

namespace FlipGraph.TwoSide

abbrev Vertex (K L S : Type*) := (Bool × K) × (L × S)

variable {K L S : Type*} {N r : ℕ} [NeZero N]

def step (side : Bool) (p d : Fin N) : Fin N := if side then p - d else p + d

theorem step_inverse (side : Bool) (p d : Fin N) : step (!side) (step side p d) d = p := by
  cases side <;> simp [step]

theorem step_inj (side : Bool) (p : Fin N) : Function.Injective (step side p) := by
  cases side <;> intro d e h
  · exact add_left_cancel h
  · exact sub_right_inj.mp h

def partner (E : K × S ≃ Fin N) (hr : r ≤ N) (x : Vertex K L S) (j : Fin r) : Vertex K L S :=
  let q := E.symm (step x.1.1 (E (x.1.2,x.2.2)) (Fin.castLE hr j))
  ((!x.1.1, q.1), (x.2.1, q.2))

omit [NeZero N] in
theorem partner_pos (E : K × S ≃ Fin N) (hr : r ≤ N) (x : Vertex K L S) (j : Fin r) :
    E ((partner E hr x j).1.2, (partner E hr x j).2.2) =
      step x.1.1 (E (x.1.2,x.2.2)) (Fin.castLE hr j) := by
  simp [partner]

theorem partner_inv (E : K × S ≃ Fin N) (hr : r ≤ N) (x : Vertex K L S) (j : Fin r) :
    partner E hr (partner E hr x j) j = x := by
  rcases x with ⟨⟨side,k⟩, l,s⟩
  simp [partner, step_inverse]

theorem partner_inj (E : K × S ≃ Fin N) (hr : r ≤ N) (x : Vertex K L S) :
    Function.Injective (partner E hr x) := by
  intro i j h
  have he := congrArg (fun y : Vertex K L S => E (y.1.2,y.2.2)) h
  simp only [partner_pos] at he
  have hh : Fin.castLE hr i = Fin.castLE hr j := step_inj _ _ he
  exact Fin.ext (congrArg (fun z : Fin N => z.val) hh)

def blue (B : L × S → L × S → Prop) (x y : Vertex K L S) : Prop :=
  x.1 = y.1 ∧ B x.2 y.2

def red (E : K × S ≃ Fin N) (hr : r ≤ N) (x y : Vertex K L S) : Prop :=
  ∃ j : Fin r, y = partner E hr x j

omit [NeZero N] in
theorem red_side {E : K × S ≃ Fin N} {hr : r ≤ N} {x y : Vertex K L S}
    (h : red E hr x y) : y.1.1 = !x.1.1 := by
  obtain ⟨j,rfl⟩ := h
  rfl

omit [NeZero N] in
theorem red_label {E : K × S ≃ Fin N} {hr : r ≤ N} {x y : Vertex K L S}
    (h : red E hr x y) : y.2.1 = x.2.1 := by
  obtain ⟨j,rfl⟩ := h
  rfl

theorem red_symm {E : K × S ≃ Fin N} {hr : r ≤ N} {x y : Vertex K L S}
    (h : red E hr x y) : red E hr y x := by
  obtain ⟨j,rfl⟩ := h
  exact ⟨j, (partner_inv E hr x j).symm⟩

omit [NeZero N] in
theorem blue_not_red {B : L × S → L × S → Prop} {E : K × S ≃ Fin N} {hr : r ≤ N}
    {x y : Vertex K L S} (h : blue B x y) : ¬red E hr x y := by
  intro h'
  have eq := (congrArg Prod.fst h.1).trans (red_side h')
  simp at eq

def graph (B : L × S → L × S → Prop) (hSym : ∀ {x y}, B x y → B y x)
    (hLabel : ∀ {x y}, B x y → x.1 ≠ y.1) (E : K × S ≃ Fin N) (hr : r ≤ N) :
    Coloring (Vertex K L S) where
  blue := blue B
  red := red E hr
  blue_symm h := ⟨h.1.symm, hSym h.2⟩
  red_symm := red_symm
  blue_irrefl _ h := hLabel h.2 rfl
  red_irrefl _ h := by simpa using red_side h
  disjoint := blue_not_red

def injectFiber (x : Vertex K L S) : (L × S) ↪ Vertex K L S :=
  ⟨fun p => (x.1,p), fun _ _ h => congrArg Prod.snd h⟩

@[simp] theorem mem_fiberMap {x y : Vertex K L S} {s : Finset (L × S)} :
    y ∈ s.map (injectFiber x) ↔ y.1 = x.1 ∧ y.2 ∈ s := by
  constructor
  · intro hy
    obtain ⟨p,hp,rfl⟩ := Finset.mem_map.mp hy
    exact ⟨rfl,hp⟩
  · rintro ⟨h,hp⟩
    exact Finset.mem_map.mpr ⟨y.2,hp,Prod.ext h.symm rfl⟩

variable [Fintype K] [Fintype L] [Fintype S]

theorem blue_neighbors (B : L × S → L × S → Prop) (x : Vertex K L S) :
    neighbors (blue B) x = (neighbors B x.2).map (injectFiber x) := by
  ext y
  rw [mem_neighbors, mem_fiberMap, mem_neighbors]
  exact and_congr_left fun _ => eq_comm

theorem red_neighbors (E : K × S ≃ Fin N) (hr : r ≤ N) (x : Vertex K L S) :
    neighbors (red E hr) x = Finset.univ.map ⟨partner E hr x, partner_inj E hr x⟩ := by
  ext y
  simp [red, eq_comm]


noncomputable def ownClosed (B : L × S → L × S → Prop) (u : L × S) : Finset (L × S) := by
  classical exact insert u (neighbors B u)

@[simp] theorem mem_ownClosed {B : L × S → L × S → Prop} {u v : L × S} :
    v ∈ ownClosed B u ↔ v = u ∨ B u v := by
  classical simp [ownClosed]

open Classical

noncomputable abbrev localFiber (B : L × S → L × S → Prop) (x : Vertex K L S) :=
  (ownClosed B x.2).map (injectFiber x)

section

variable (B : L × S → L × S → Prop) (hSym : ∀ {x y}, B x y → B y x)
  (hLabel : ∀ {x y}, B x y → x.1 ≠ y.1) (E : K × S ≃ Fin N) (hr : r ≤ N)

local notation "G" => graph B hSym hLabel E hr
local notation "H" => localFiber B
local notation "R" => neighbors (red E hr)

theorem closed_eq (x : Vertex K L S) :
    (G).closed x = H x ∪ R x := by
  classical
  ext y
  simp only [Coloring.mem_closed, Coloring.adj, graph, blue, Finset.mem_union, mem_fiberMap,
    mem_ownClosed, mem_neighbors]
  constructor
  · rintro (rfl | ⟨hf,he⟩ | he)
    · exact Or.inl ⟨rfl,Or.inl rfl⟩
    · exact Or.inl ⟨hf.symm,Or.inr he⟩
    · exact Or.inr he
  · rintro (⟨hf,he|he⟩ | he)
    · exact Or.inl (Prod.ext hf he)
    · exact Or.inr (Or.inl ⟨hf.symm,he⟩)
    · exact Or.inr (Or.inr he)

omit [NeZero N] in
theorem disjoint_sides (x : Vertex K L S) : Disjoint (H x) (R x) := by
  apply Finset.disjoint_left.mpr
  intro y hy hred
  have hs := congrArg Prod.fst (mem_fiberMap.mp hy).1
  have hd := red_side (mem_neighbors.mp hred)
  rw [hs] at hd
  simp at hd

theorem red_degree (x : Vertex K L S) : (R x).card = r := by simp [red_neighbors]

theorem red_star {x y z : Vertex K L S} (hy : y ∈ (G).closed x) (hz : z ∈ (G).closed x)
    (he : red E hr y z) : y = x ∨ z = x := by
  rw [closed_eq, Finset.mem_union] at hy hz
  rcases hy with h₁ | h₁ <;> rcases hz with h₂ | h₂
  · have sy := congrArg Prod.fst (mem_fiberMap.mp h₁).1
    have sz := congrArg Prod.fst (mem_fiberMap.mp h₂).1
    have hd := red_side he
    rw [sy,sz] at hd
    simp at hd
  · left
    obtain ⟨hf,hm⟩ := mem_fiberMap.mp h₁
    rcases mem_ownClosed.mp hm with h | h
    · exact Prod.ext hf h
    · exact False.elim (hLabel h ((red_label (mem_neighbors.mp h₂)).symm.trans (red_label he)))
  · right
    obtain ⟨hf,hm⟩ := mem_fiberMap.mp h₂
    rcases mem_ownClosed.mp hm with h | h
    · exact Prod.ext hf h
    · exact False.elim (hLabel h ((red_label (mem_neighbors.mp h₁)).symm.trans (red_label he).symm))
  · have sy := red_side (mem_neighbors.mp h₁)
    have sz := red_side (mem_neighbors.mp h₂)
    have hd := red_side he
    rw [sy,sz] at hd
    simp at hd

open Classical in
theorem blue_local {x y : Vertex K L S} (hy : y ∈ H x) :
    ((G).closed x).filter (blue B y) = ((ownClosed B x.2).filter (B y.2)).map (injectFiber x) := by
  ext z
  have hf := (mem_fiberMap.mp hy).1
  simp only [Finset.mem_filter, mem_fiberMap, blue, closed_eq, Finset.mem_union, mem_neighbors]
  constructor
  · rintro ⟨hz,hf',hed⟩
    have hfx := hf'.symm.trans hf
    refine ⟨hfx,?_,hed⟩
    rcases hz with h | h
    · exact h.2
    · have cs := congrArg Prod.fst hfx
      have rs := red_side h
      rw [cs] at rs
      simp at rs
  · rintro ⟨hfx,hz,he⟩
    exact ⟨Or.inl ⟨hfx,hz⟩,hf.trans hfx.symm,he⟩

open Classical in
theorem blue_outside {x y : Vertex K L S} (hy : y ∈ R x) :
    ((G).closed x).filter (blue B y) = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro z hz
  obtain ⟨hc,he⟩ := Finset.mem_filter.mp hz
  have hy' := mem_neighbors.mp hy
  rw [closed_eq, Finset.mem_union] at hc
  rcases hc with h | h
  · have hs := congrArg Prod.fst (he.1.trans (mem_fiberMap.mp h).1)
    have hd := red_side hy'
    rw [hs] at hd
    simp at hd
  · exact hLabel he.2 ((red_label hy').trans (red_label (mem_neighbors.mp h)).symm)

theorem blue_count (x : Vertex K L S) :
    orderedEdges (G).blue ((G).closed x) = orderedEdges B (ownClosed B x.2) := by
  classical
  unfold orderedEdges
  change (∑ y ∈ (G).closed x, (((G).closed x).filter (blue B y)).card) = _
  conv_lhs => arg 1; rw [closed_eq]
  rw [Finset.sum_union (disjoint_sides B E hr x)]
  have hd : ∑ y ∈ R x, (((G).closed x).filter (blue B y)).card = 0 := by
    apply Finset.sum_eq_zero
    intro y hy
    rw [blue_outside B hSym hLabel E hr hy, Finset.card_empty]
  rw [hd, Nat.add_zero, Finset.sum_map]
  apply Finset.sum_congr rfl
  intro u hu
  have hc : injectFiber x u ∈ H x := Finset.mem_map_of_mem _ hu
  rw [blue_local B hSym hLabel E hr hc, Finset.card_map]
  rfl

open Classical in
theorem red_local_center (x : Vertex K L S) : ((G).closed x).filter (red E hr x) = R x := by
  ext z
  simp only [Finset.mem_filter, mem_neighbors, closed_eq, Finset.mem_union]
  exact ⟨And.right, fun h => ⟨Or.inr h,h⟩⟩

open Classical in
theorem red_local_own {x y : Vertex K L S} (hy : y ∈ H x) (hn : y ≠ x) :
    ((G).closed x).filter (red E hr y) = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro z hz
  obtain ⟨hc,he⟩ := Finset.mem_filter.mp hz
  have hc' : y ∈ (G).closed x := closed_eq B hSym hLabel E hr x ▸ Finset.mem_union_left _ hy
  have eq := (red_star B hSym hLabel E hr hc' hc he).resolve_left hn
  subst z
  exact (Finset.disjoint_left.mp (disjoint_sides B E hr x) hy)
    (mem_neighbors.mpr (red_symm he))

open Classical in
theorem red_local_opposite {x y : Vertex K L S} (hy : y ∈ R x) :
    ((G).closed x).filter (red E hr y) = {x} := by
  ext z
  simp only [Finset.mem_filter, Finset.mem_singleton]
  have hc' : y ∈ (G).closed x := closed_eq B hSym hLabel E hr x ▸ Finset.mem_union_right _ hy
  have hy' := mem_neighbors.mp hy
  have hn : y ≠ x := by
    rintro rfl
    have hd := red_side hy'
    simp at hd
  refine ⟨fun h => (red_star B hSym hLabel E hr hc' h.1 h.2).resolve_left hn, ?_⟩
  rintro rfl
  exact ⟨Coloring.mem_closed.mpr (Or.inl rfl), red_symm hy'⟩

theorem red_count (x : Vertex K L S) : orderedEdges (G).red ((G).closed x) = 2*r := by
  classical
  unfold orderedEdges
  change (∑ y ∈ (G).closed x, (((G).closed x).filter (red E hr y)).card) = _
  conv_lhs => arg 1; rw [closed_eq]
  rw [Finset.sum_union (disjoint_sides B E hr x)]
  have ho : ∑ y ∈ H x, (((G).closed x).filter (red E hr y)).card = r := by
    rw [Finset.sum_eq_single x, red_local_center, red_degree]
    · intro y hy hn
      rw [red_local_own B hSym hLabel E hr hy hn, Finset.card_empty]
    · simp only [mem_fiberMap, mem_ownClosed, true_or, and_self, not_true_eq_false,
        false_implies]
  have hf : ∑ y ∈ R x, (((G).closed x).filter (red E hr y)).card = ∑ _y ∈ R x, 1 := by
    apply Finset.sum_congr rfl
    intro y hy
    rw [red_local_opposite B hSym hLabel E hr hy, Finset.card_singleton]
  rw [ho,hf]
  simp [red_degree, Nat.two_mul]

theorem isFlip {b : ℕ} (hdeg : ∀ u, (neighbors B u).card = b)
    (hcount : ∀ u, 2*(r+1) ≤ orderedEdges B (ownClosed B u)) : IsFlip G b r where
  blue_degree x := by
    change (neighbors (blue B) x).card = b
    rw [blue_neighbors, Finset.card_map, hdeg]
  red_degree := red_degree E hr
  more_blue x := by
    rw [red_count, blue_count]
    simpa [Nat.mul_add] using hcount x.2

end

theorem order (k t m : ℕ) : Fintype.card (Vertex (Fin k) (Fin t) (Fin m)) = 2*k*t*m := by
  simp [Vertex, Nat.mul_assoc]

end FlipGraph.TwoSide
