import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import FlipCore

/-!
# A cyclic matching construction for flip graphs

Co-authors and owners: Cole Dexter (@cole-dexter) and GPT 6.2 Astra.

Each of the `r+1` fibers is a blue clique on `b+1` vertices. Between any two
fibers the red edges form the perfect matching obtained by adding one to the
coordinate when moving from the smaller index to the larger index.

The two local counts use ordered edges and are twice the undirected counts
of Caro, Lauri, Mifsud, Yuster and Zarb, *Flip colouring of graphs*.
-/

namespace FlipGraph.Cyclic

abbrev Vertex (b r : ℕ) := Fin (r + 1) × ZMod (b + 1)

variable {b r : ℕ}

def blue (x y : Vertex b r) : Prop := x.1 = y.1 ∧ x.2 ≠ y.2

def red (x y : Vertex b r) : Prop :=
  (x.1 < y.1 ∧ y.2 = x.2 + 1) ∨ (y.1 < x.1 ∧ x.2 = y.2 + 1)

theorem blue_symm {x y : Vertex b r} (h : blue x y) : blue y x := ⟨h.1.symm, h.2.symm⟩

theorem red_symm {x y : Vertex b r} (h : red x y) : red y x := h.symm

theorem red_ne_fiber {x y : Vertex b r} (h : red x y) : x.1 ≠ y.1 := by
  rcases h with ⟨lt, _⟩ | ⟨lt, _⟩
  exact lt.ne
  exact lt.ne'

theorem red_unique {x y z : Vertex b r} (hy : red x y) (hz : red x z) (he : y.1 = z.1) :
    y = z := by
  apply Prod.ext he
  rcases hy with ⟨hlt, hy⟩ | ⟨hlt, hy⟩ <;> rcases hz with ⟨hlt', hz⟩ | ⟨hlt', hz⟩
  · exact hy.trans hz.symm
  · exact False.elim (hlt.asymm (he ▸ hlt'))
  · exact False.elim (hlt'.asymm (he ▸ hlt))
  · exact add_right_cancel (hy.symm.trans hz)

/-- Sorting the three distinct fibers would make a two-step and a one-step shift equal. -/
theorem red_no_triangle (hb : 1 ≤ b) {x y z : Vertex b r}
    (xy : red x y) (yz : red y z) (xz : red x z) : False := by
  let : Fact (1 < b + 1) := ⟨by omega⟩
  have bad (a c d : ZMod (b+1)) (hc : c = a + 1) (hd : d = c + 1) (h' : d = a + 1) :
      False := by
    have h : c + 1 = c + 0 := by rw [← hd, h', ← hc, add_zero]
    exact one_ne_zero (add_left_cancel h)
  rcases xy with ⟨h₁, e₁⟩ | ⟨h₁, e₁⟩ <;> rcases yz with ⟨h₂, e₂⟩ | ⟨h₂, e₂⟩ <;>
    rcases xz with ⟨h₃, e₃⟩ | ⟨h₃, e₃⟩
  · exact bad _ _ _ e₁ e₂ e₃
  · exact (lt_trans h₁ h₂).asymm h₃
  · exact bad _ _ _ e₃ e₂ e₁
  · exact bad _ _ _ e₃ e₁ e₂
  · exact bad _ _ _ e₁ e₃ e₂
  · exact bad _ _ _ e₂ e₃ e₁
  · exact (lt_trans h₂ h₁).asymm h₃
  · exact bad _ _ _ e₂ e₁ e₃

def fiber (x : Vertex b r) : Finset (Vertex b r) :=
  Finset.univ.map ⟨fun a => (x.1, a), fun _ _ h => congrArg Prod.snd h⟩

@[simp] theorem mem_fiber {x y : Vertex b r} : y ∈ fiber x ↔ y.1 = x.1 := by
  constructor
  · intro hy
    obtain ⟨a, _, ha⟩ := Finset.mem_map.mp hy
    exact (congrArg Prod.fst ha).symm
  · intro hy
    exact Finset.mem_map.mpr ⟨y.2, Finset.mem_univ _, Prod.ext hy.symm rfl⟩

@[simp] theorem card_fiber (x : Vertex b r) : (fiber x).card = b + 1 := by
  simp [fiber, ZMod.card]

def partner (x : Vertex b r) (i : Fin (r+1)) : Vertex b r :=
  (i, if x.1 < i then x.2 + 1 else x.2 - 1)

def redNeighbors (x : Vertex b r) : Finset (Vertex b r) :=
  (Finset.univ.erase x.1).map ⟨partner x, fun _ _ h => congrArg Prod.fst h⟩

theorem red_partner (x : Vertex b r) (i : Fin (r+1)) (hi : i ≠ x.1) :
    red x (partner x i) := by
  by_cases h : x.1 < i
  · exact Or.inl ⟨h, by simp [partner, h]⟩
  · exact Or.inr ⟨lt_of_le_of_ne (le_of_not_gt h) hi, by simp [partner, h]⟩

@[simp] theorem mem_redNeighbors {x y : Vertex b r} : y ∈ redNeighbors x ↔ red x y := by
  constructor
  · intro hy
    obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hy
    exact red_partner x i (Finset.mem_erase.mp hi).1
  · intro hy
    apply Finset.mem_map.mpr
    have hi := (red_ne_fiber hy).symm
    exact ⟨y.1, Finset.mem_erase.mpr ⟨hi, Finset.mem_univ _⟩,
      red_unique (red_partner x y.1 hi) hy rfl⟩

@[simp] theorem card_redNeighbors (x : Vertex b r) : (redNeighbors x).card = r := by
  simp [redNeighbors]

theorem fiber_disjoint (x : Vertex b r) : Disjoint (fiber x) (redNeighbors x) := by
  apply Finset.disjoint_left.mpr
  intro y hy hr
  exact red_ne_fiber (mem_redNeighbors.mp hr) (mem_fiber.mp hy).symm

def graph (b r : ℕ) : Coloring (Vertex b r) where
  blue := blue
  red := red
  blue_symm := blue_symm
  red_symm := red_symm
  blue_irrefl _ h := h.2 rfl
  red_irrefl _ h := red_ne_fiber h rfl
  disjoint h k := red_ne_fiber k h.1

theorem blue_iff {x y : Vertex b r} : blue x y ↔ y ∈ fiber x ∧ y ≠ x := by
  rw [mem_fiber]
  constructor
  · rintro ⟨h₁,h₂⟩
    exact ⟨h₁.symm, fun h => h₂ (congrArg Prod.snd h.symm)⟩
  · rintro ⟨h₁,h₂⟩
    exact ⟨h₁.symm, fun h => h₂ (Prod.ext h₁ h.symm)⟩

theorem blue_neighbors (x : Vertex b r) :
    neighbors (graph b r).blue x = (fiber x).erase x := by
  ext y
  simp only [mem_neighbors, Finset.mem_erase, graph]
  rw [blue_iff, and_comm]

theorem red_neighbors (x : Vertex b r) :
    neighbors (graph b r).red x = redNeighbors x := by
  ext y
  simp [graph]

theorem closed_eq (x : Vertex b r) : (graph b r).closed x = fiber x ∪ redNeighbors x := by
  ext y
  simp only [Coloring.mem_closed, Coloring.adj, graph, blue_iff, Finset.mem_union, mem_redNeighbors]
  by_cases h : y = x
  · subst y
    simp
  · simp [h]

theorem same_fiber {x y : Vertex b r} (hy : y ∈ fiber x) : fiber y = fiber x := by
  ext z
  simp only [mem_fiber]
  rw [mem_fiber.mp hy]

theorem blue_none_outside {x y z : Vertex b r} (hy : red x y) (hz : z ∈ (graph b r).closed x) :
    ¬blue y z := by
  intro h
  rw [closed_eq, Finset.mem_union] at hz
  rcases hz with rz | rz
  · exact red_ne_fiber hy (h.1.trans (mem_fiber.mp rz)).symm
  · exact h.2 (congrArg Prod.snd (red_unique hy (mem_redNeighbors.mp rz) h.1))

theorem red_only_center (hb : 1 ≤ b) {x y z : Vertex b r} (hy : red x y)
    (hz : z ∈ (graph b r).closed x) (h : red y z) : z = x := by
  rw [closed_eq, Finset.mem_union] at hz
  rcases hz with rz | rz
  · exact red_unique h (red_symm hy) (mem_fiber.mp rz)
  · exact False.elim (red_no_triangle hb hy h (mem_redNeighbors.mp rz))

open Classical in
theorem blue_local_fiber {x y : Vertex b r} (hy : y ∈ fiber x) :
    ((graph b r).closed x).filter (blue y) =
      (fiber x).erase y := by
  classical
  ext z
  simp only [Finset.mem_filter, Finset.mem_erase, blue_iff, same_fiber hy]
  constructor
  · rintro ⟨_,h,hn⟩
    exact ⟨hn,h⟩
  · rintro ⟨hn,h⟩
    exact ⟨(closed_eq x ▸ Finset.mem_union_left _ h),h,hn⟩

open Classical in
theorem blue_local_outside {x y : Vertex b r} (hy : y ∈ redNeighbors x) :
    ((graph b r).closed x).filter (blue y) = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro z hz
  obtain ⟨hc,he⟩ := Finset.mem_filter.mp hz
  exact blue_none_outside (mem_redNeighbors.mp hy) hc he

open Classical in
theorem red_local_center (x : Vertex b r) :
    ((graph b r).closed x).filter (red x) = redNeighbors x := by
  ext z
  simp only [Finset.mem_filter, mem_redNeighbors, closed_eq, Finset.mem_union]
  exact ⟨And.right, fun h => ⟨Or.inr h, h⟩⟩

open Classical in
theorem red_local_fiber {x y : Vertex b r} (hy : y ∈ fiber x) (h : y ≠ x) :
    ((graph b r).closed x).filter (red y) = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro z hz
  obtain ⟨hc, he⟩ := Finset.mem_filter.mp hz
  rw [closed_eq, Finset.mem_union] at hc
  rcases hc with h₁ | h₂
  · exact red_ne_fiber he ((mem_fiber.mp hy).trans (mem_fiber.mp h₁).symm)
  · exact h (red_unique (red_symm he) (red_symm (mem_redNeighbors.mp h₂)) (mem_fiber.mp hy))

open Classical in
theorem red_local_outside (hb : 1 ≤ b) {x y : Vertex b r} (hy : y ∈ redNeighbors x) :
    ((graph b r).closed x).filter (red y) = {x} := by
  ext z
  simp only [Finset.mem_filter, Finset.mem_singleton]
  refine ⟨fun h => red_only_center hb (mem_redNeighbors.mp hy) h.1 h.2, ?_⟩
  rintro rfl
  exact ⟨Coloring.mem_closed.mpr (Or.inl rfl), red_symm (mem_redNeighbors.mp hy)⟩

/-- All local blue edges lie in the central clique. -/
theorem blue_count (x : Vertex b r) :
    orderedEdges (graph b r).blue ((graph b r).closed x) = (b+1)*b := by
  classical
  unfold orderedEdges
  change (∑ y ∈ (graph b r).closed x, (((graph b r).closed x).filter (blue y)).card) = _
  conv_lhs => arg 1; rw [closed_eq]
  rw [Finset.sum_union (fiber_disjoint x)]
  have hf : ∑ y ∈ fiber x, (((graph b r).closed x).filter (blue y)).card =
      ∑ _y ∈ fiber x, b := by
    apply Finset.sum_congr rfl
    intro y hy
    rw [blue_local_fiber hy, Finset.card_erase_of_mem hy, card_fiber]
    omega
  have ho : ∑ y ∈ redNeighbors x, (((graph b r).closed x).filter (blue y)).card = 0 := by
    apply Finset.sum_eq_zero
    intro y hy
    rw [blue_local_outside hy, Finset.card_empty]
  rw [hf, ho]
  simp

/-- The local red edges form a star with center `x`. -/
theorem red_count (hb : 1 ≤ b) (x : Vertex b r) :
    orderedEdges (graph b r).red ((graph b r).closed x) = 2*r := by
  classical
  unfold orderedEdges
  change (∑ y ∈ (graph b r).closed x, (((graph b r).closed x).filter (red y)).card) = _
  conv_lhs => arg 1; rw [closed_eq]
  rw [Finset.sum_union (fiber_disjoint x)]
  have hf : ∑ y ∈ fiber x, (((graph b r).closed x).filter (red y)).card = r := by
    rw [Finset.sum_eq_single x, red_local_center, card_redNeighbors]
    · intro y hy hn
      rw [red_local_fiber hy hn, Finset.card_empty]
    · simp
  have ho : ∑ y ∈ redNeighbors x, (((graph b r).closed x).filter (red y)).card =
      ∑ _y ∈ redNeighbors x, 1 := by
    apply Finset.sum_congr rfl
    intro y hy
    rw [red_local_outside hb hy, Finset.card_singleton]
  rw [hf, ho]
  simp [two_mul]

theorem isFlip (hb : 1 ≤ b) (hr : 2*(r+1) ≤ (b+1)*b) : IsFlip (graph b r) b r where
  blue_degree x := by
    rw [blue_neighbors, Finset.card_erase_of_mem (mem_fiber.mpr rfl), card_fiber]
    omega
  red_degree x := by rw [red_neighbors, card_redNeighbors]
  more_blue x := by rw [red_count hb, blue_count]; omega

theorem order (b r : ℕ) : Fintype.card (Vertex b r) = (r+1)*(b+1) := by
  simp [Vertex, ZMod.card]

/-- The largest allowed red degree in the two-color problem. -/
theorem boundary_isFlip (b : ℕ) (hb : 3 ≤ b) :
    IsFlip (graph b ((b+1).choose 2 - 1)) b ((b+1).choose 2 - 1) := by
  apply isFlip (by omega)
  have h : (b+1)*b = (b+1).choose 2 * 2 := by
    simpa using Nat.add_one_mul_choose_eq b 1
  have hpos : 0 < (b+1).choose 2 := Nat.choose_pos (by omega)
  omega

end FlipGraph.Cyclic
