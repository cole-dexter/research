import FirstOffsetDouble
import Mathlib.Combinatorics.SimpleGraph.CycleGraph
import Mathlib.Tactic.Abel

/-! Cubic prism witnesses of every admissible even order.
Co-authors and owners: Cole Dexter and GPT 6.2 Astra. -/

namespace TriangleRegular.FirstOffset
open Finset SimpleGraph

/-- The cycle of length at least four is triangle-free and 2-regular. -/
theorem long_cycle_parameters (m : ℕ) : IsTriangleRegular (cycleGraph (m+4)) 2 0 := by
  let G := cycleGraph (m+4)
  refine ⟨fun _ => cycleGraph_degree_three_le,?_⟩
  intro v
  have cross : ¬G.Adj (v-1) (v+1) := by
    rw [show G.Adj (v-1) (v+1) ↔ ((v-1)-(v+1)=1 ∨ (v+1)-(v-1)=1) from cycleGraph_adj]
    rintro (h|h)
    · have z : (0 : Fin (m+4))=3 := calc
        0 = ((v-1)-(v+1))+1+1 := by abel
        _ = 1+1+1 := by rw [h]
        _ = 3 := rfl
      exact (ne_of_beq_false rfl : (0 : Fin (m+4))≠3) z
    · have z : (1 : Fin (m+4))=0 := calc
        1 = ((v+1)-(v-1))-1 := by abel
        _ = 0 := by rw [h,sub_self]
      exact (ne_of_beq_false rfl : (1 : Fin (m+4))≠0) z
  have pair : G.neighborFinset v={v-1,v+1} := cycleGraph_neighborFinset
  have empty (x : Fin (m+4)) (hx : x∈G.neighborFinset v) :
      G.neighborFinset x ∩ G.neighborFinset v=∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro y hy
    obtain ⟨xy,vy⟩ := mem_inter.mp hy
    rw [pair] at hx vy
    rcases mem_insert.mp hx with rfl|hx
    · rcases mem_insert.mp vy with rfl|vy
      · exact G.notMem_neighborFinset_self _ xy
      · rw [mem_singleton.mp vy] at xy
        exact cross ((G.mem_neighborFinset _ _).mp xy)
    · rw [mem_singleton.mp hx] at xy
      rcases mem_insert.mp vy with rfl|vy
      · exact cross ((G.mem_neighborFinset _ _).mp xy).symm
      · rw [mem_singleton.mp vy] at xy
        exact G.notMem_neighborFinset_self _ xy
  have z := sum_common G v
  have zero : ∀ x∈G.neighborFinset v,(G.neighborFinset x ∩ G.neighborFinset v).card=0 := by
    intro x hx; rw [empty x hx,card_empty]
  have hh := sum_congr rfl zero
  simp only [sum_const_zero] at hh
  change trianglesAt G v=0
  omega

end TriangleRegular.FirstOffset
