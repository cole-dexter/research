import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! Co-authors and owners: Cole Dexter (@cole-dexter) and GPT 6.2 Astra. -/

namespace FlipGraph

structure Coloring (V : Type*) where
  blue : V → V → Prop
  red : V → V → Prop
  blue_symm : ∀ {x y}, blue x y → blue y x
  red_symm : ∀ {x y}, red x y → red y x
  blue_irrefl : ∀ x, ¬blue x x
  red_irrefl : ∀ x, ¬red x x
  disjoint : ∀ {x y}, blue x y → ¬red x y

def Coloring.adj {V : Type*} (g : Coloring V) (x y : V) : Prop := g.blue x y ∨ g.red x y

noncomputable def neighbors {V : Type*} [Fintype V] (rel : V → V → Prop) (v : V) :
    Finset V := by classical exact Finset.univ.filter (rel v)

@[simp] theorem mem_neighbors {V : Type*} [Fintype V] {rel : V → V → Prop} {v w : V} :
    w ∈ neighbors rel v ↔ rel v w := by classical simp [neighbors]

noncomputable def Coloring.closed {V : Type*} [Fintype V] (g : Coloring V) (v : V) :
    Finset V := by classical exact insert v (neighbors g.adj v)

@[simp] theorem Coloring.mem_closed {V : Type*} [Fintype V] {g : Coloring V} {v w : V} :
    w ∈ g.closed v ↔ w = v ∨ g.adj v w := by classical simp [Coloring.closed]

noncomputable def orderedEdges {V : Type*} (rel : V → V → Prop) (s : Finset V) : ℕ := by
  classical exact ∑ x ∈ s, (s.filter (rel x)).card

structure IsFlip {V : Type*} [Fintype V] (g : Coloring V) (b r : ℕ) : Prop where
  blue_degree : ∀ v, (neighbors g.blue v).card = b
  red_degree : ∀ v, (neighbors g.red v).card = r
  more_blue : ∀ v, orderedEdges g.red (g.closed v) + 2 ≤ orderedEdges g.blue (g.closed v)

structure Rigid {V : Type*} (g : Coloring V) : Prop where
  close_blue : ∀ {v x y}, g.blue v x → g.blue v y → x ≠ y → g.adj x y
  red_independent : ∀ {v x y}, g.red v x → g.red v y → ¬g.adj x y

def BlueBlock {V : Type*} (g : Coloring V) (x y : V) : Prop :=
  x=y ∨ g.blue x y ∨ ∃ z, g.blue x z ∧ g.blue z y

end FlipGraph
