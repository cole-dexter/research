import FlipCore
import Mathlib.Tactic.FinCases

/-! A fourteen-vertex (3,4)-flip graph.
Co-authors and owners: Cole Dexter and GPT 6.2 Astra.
The label 2*a+e represents the element (a,e) of the dihedral group of order 14. -/

namespace FlipGraph.SmallOrder

private def difference (x y : Fin 14) : Nat :=
  2 * (if x.val % 2 = 0 then (y.val / 2 + 7 - x.val / 2) % 7
       else (x.val / 2 + 7 - y.val / 2) % 7) + (y.val + x.val) % 2

private def blue (x y : Fin 14) : Bool := [1,2,12].contains (difference x y)
private def red (x y : Fin 14) : Bool := [3,4,9,10].contains (difference x y)

set_option maxRecDepth 10000
set_option maxHeartbeats 6000000

def fourteen : Coloring (Fin 14) where
  blue := fun x y => blue x y
  red := fun x y => red x y
  blue_symm := by decide
  red_symm := by decide
  blue_irrefl := by decide
  red_irrefl := by decide
  disjoint := by decide

private def hood (x : Fin 14) : Finset (Fin 14) :=
  Finset.univ.filter fun y => y=x ∨ blue x y ∨ red x y

private def count (c : Fin 14 → Fin 14 → Bool) (S : Finset (Fin 14)) :=
  ∑ i ∈ S, (S.filter fun j => c i j = true).card

private theorem deg (c : Fin 14 → Fin 14 → Bool) (x : Fin 14) :
    neighbors (fun i j => c i j = true) x = Finset.univ.filter (fun y => c x y = true) := by
  ext
  simp

private theorem closed_eq (v : Fin 14) : fourteen.closed v = hood v := by
  ext
  simp [hood,Coloring.adj,fourteen]

private theorem edges_eq (c : Fin 14 → Fin 14 → Bool) (S : Finset (Fin 14)) :
    orderedEdges (fun i j => c i j = true) S = count c S := by
  classical
  unfold orderedEdges count
  apply Finset.sum_congr rfl
  intro x _
  congr 1
  ext
  simp

theorem fourteen_is_flip : IsFlip fourteen 3 4 := by
  constructor
  · intro v
    change (neighbors (fun i j => blue i j = true) v).card=3
    rw [deg]
    exact (by decide : ∀ i : Fin 14, (Finset.univ.filter fun j => blue i j = true).card=3) v
  · intro v
    change (neighbors (fun i j => red i j = true) v).card=4
    rw [deg]
    exact (by decide : ∀ i : Fin 14, (Finset.univ.filter fun j => red i j = true).card=4) v
  · intro v
    rw [closed_eq]
    change orderedEdges (fun i j => red i j = true) (hood v) + 2 ≤ orderedEdges (fun i j => blue i j = true) (hood v)
    rw [edges_eq, edges_eq]
    exact (by decide : ∀ i : Fin 14, count red (hood i) + 2 ≤ count blue (hood i)) v

end FlipGraph.SmallOrder
