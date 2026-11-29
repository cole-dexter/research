import TriangleCluster
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Linarith

/-! Closed neighborhood rows of a finite graph with constant degree and
constant triangle count at each vertex.
Co-authors and owners: Cole Dexter and GPT 6.2 Astra. -/
namespace TriangleRegular
open Finset SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The closed neighborhood of a vertex, as a finite row. -/
def closedRow (v : V) : Finset V := insert v (G.neighborFinset v)

/-- Edges in the induced graph on the open neighborhood, one per triangle at v. -/
noncomputable def trianglesAt (v : V) : ℕ := by
  classical exact (G.induce (G.neighborFinset v : Set V)).edgeFinset.card

@[simp] theorem mem_closedRow {v x : V} :
    x ∈ closedRow G v ↔ x=v ∨ G.Adj v x := by simp [closedRow]

theorem closedRow_symm (x y : V) : x ∈ closedRow G y ↔ y ∈ closedRow G x := by
  simp only [mem_closedRow]
  exact or_congr eq_comm (G.adj_comm y x)

theorem card_closedRow (v : V) : (closedRow G v).card = G.degree v+1 := by
  simp [closedRow]

theorem sum_common (v : V) :
    ∑ u ∈ G.neighborFinset v, (G.neighborFinset u ∩ G.neighborFinset v).card =
       2*trianglesAt G v := by
  classical
  let s := G.neighborFinset v
  let I := G.induce (s : Set V)
  have point (a : (s : Set V)) : I.degree a = (G.neighborFinset a.val ∩ s).card := by
    change (I.neighborFinset a).card = _
    refine Finset.card_bij' (s:=I.neighborFinset a) (t:=G.neighborFinset a.val ∩ s)
      (fun (b : (s : Set V)) _ => b.val)
      (fun x hx => (⟨x,(Finset.mem_inter.mp hx).2⟩ : (s : Set V))) ?_ ?_ ?_ ?_
    · intro b hb
      exact Finset.mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr ((I.mem_neighborFinset _ _).mp hb), b.prop⟩
    · intro x hx
      exact (I.mem_neighborFinset _ _).mpr ((G.mem_neighborFinset _ _).mp (Finset.mem_inter.mp hx).1)
    · intro b _; rfl
    · intro x _; rfl
  have degree_sum := I.sum_degrees_eq_twice_card_edges
  simp only [point] at degree_sum
  change ∑ u ∈ s, (G.neighborFinset u ∩ s).card = 2*I.edgeFinset.card
  rw [← Finset.sum_coe_sort s (fun u => (G.neighborFinset u ∩ s).card)]
  exact degree_sum

private theorem overlap {v u : V} (hu : u ∈ G.neighborFinset v) :
    (closedRow G u ∩ closedRow G v).card =
      (G.neighborFinset u ∩ G.neighborFinset v).card+2 := by
  have adj : G.Adj v u := (G.mem_neighborFinset v u).mp hu
  have vu : v≠u := adj.ne
  have eq : closedRow G u ∩ closedRow G v =
      insert u (insert v (G.neighborFinset u ∩ G.neighborFinset v)) := by
    ext x
    simp only [mem_inter,mem_closedRow,mem_insert,mem_neighborFinset]
    constructor
    · rintro ⟨h₁,h₂⟩
      tauto
    · rintro (rfl | rfl | h)
      · exact ⟨Or.inl rfl,Or.inr adj⟩
      · exact ⟨Or.inr adj.symm,Or.inl rfl⟩
      · exact ⟨Or.inr h.1,Or.inr h.2⟩
  rw [eq,card_insert_of_notMem (by simp [vu.symm]),card_insert_of_notMem (by simp)]

theorem closedRow_loss (r : ℕ) (degree : ∀ x, G.degree x = r) (v : V) :
    ∑ u ∈ closedRow G v, (closedRow G u \ closedRow G v).card =
      2*(r.choose 2 - trianglesAt G v) := by
  classical
  have one (u : V) (hu : u ∈ G.neighborFinset v) :
      (closedRow G u \ closedRow G v).card +
      (G.neighborFinset u ∩ G.neighborFinset v).card + 1 = r := by
    have h := Finset.card_sdiff_add_card_inter (closedRow G u) (closedRow G v)
    rw [overlap G hu,card_closedRow,degree] at h
    omega
  have aggregate := Finset.sum_congr rfl one
  simp only [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,
    SimpleGraph.card_neighborFinset_eq_degree,degree,mul_one,sum_common] at aggregate
  change ∑ u ∈ insert v (G.neighborFinset v), (closedRow G u \ closedRow G v).card = _
  rw [Finset.sum_insert (G.notMem_neighborFinset_self v),Finset.sdiff_self, Finset.card_empty,zero_add]
  have pair : 2*(r.choose 2) + r = r*r := by
    cases r with
    | zero => decide
    | succ m =>
      have h := Nat.add_one_mul_choose_eq m 1
      simp only [Nat.choose_one_right] at h
      nlinarith only [h]
  change (∑ u ∈ G.neighborFinset v, (closedRow G u \ closedRow G v).card) + 2*trianglesAt G v + r = r*r at aggregate
  omega

theorem closedRow_missing (r : ℕ) (degree : ∀ x, G.degree x = r) (v : V) :
    ∑ u ∈ closedRow G v, (closedRow G v \ closedRow G u).card =
      2*(r.choose 2 - trianglesAt G v) := by
  rw [←closedRow_loss G r degree v]
  apply Finset.sum_congr rfl
  intro u _
  have a := Finset.card_sdiff_add_card_inter (closedRow G u) (closedRow G v)
  have b := Finset.card_sdiff_add_card_inter (closedRow G v) (closedRow G u)
  rw [Finset.inter_comm] at b
  simp only [card_closedRow,degree] at a b
  omega

/-- Every vertex has degree r and belongs to exactly c triangles. -/
structure IsTriangleRegular (r c : ℕ) : Prop where
  degree_eq : ∀ v, G.degree v = r
  triangles_eq : ∀ v, trianglesAt G v = c

theorem regular_rowLoss {r c : ℕ} (h : IsTriangleRegular G r c) (v : V) :
    rowLoss (closedRow G) v = 2*(r.choose 2-c) := by
  change (∑ u ∈ closedRow G v, (closedRow G u \ closedRow G v).card) = _
  rw [closedRow_loss G r h.degree_eq,h.triangles_eq]

theorem regular_missing {r c : ℕ} (h : IsTriangleRegular G r c) (v : V) :
    (∑ u ∈ closedRow G v, (closedRow G v \ closedRow G u).card) = 2*(r.choose 2-c) := by
  rw [closedRow_missing G r h.degree_eq,h.triangles_eq]

theorem regular_card {r c : ℕ} (h : IsTriangleRegular G r c) (v : V) :
    (closedRow G v).card = r+1 := by rw [card_closedRow,h.degree_eq]

end TriangleRegular
