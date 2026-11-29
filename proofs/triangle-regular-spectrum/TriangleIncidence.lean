import TriangleCliques

/-! The incidence count of vertices and triangles in a finite simple graph.
Co-authors and owners: Cole Dexter and GPT 6.2 Astra. -/

namespace TriangleRegular
open Finset SimpleGraph
variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Each triangle contributes to exactly three local triangle counts. -/
theorem sum_trianglesAt : (∑ x : V,trianglesAt G x)=3*(G.cliqueFinset 3).card := by
  classical
  calc
    _ = ∑ x : V,∑ T∈G.cliqueFinset 3,if x∈T then 1 else 0 := by
      apply sum_congr rfl
      intro x _
      rw [trianglesAt_eq_cliques,card_eq_sum_ones,sum_filter]
    _ = ∑ T∈G.cliqueFinset 3,(∑ x : V,if x∈T then 1 else 0) := sum_comm
    _ = ∑ _T∈G.cliqueFinset 3,(3:ℕ) := by
      apply sum_congr rfl
      intro T hT
      rw [←sum_filter]
      simpa using (mem_cliqueFinset_iff.mp hT).2
    _ = _ := by simp [mul_comm]

theorem cubic_order_six {reg : IsTriangleRegular G 3 1} : 6∣Fintype.card V := by
  have tri := sum_trianglesAt G
  rw [show (∑ v : V,trianglesAt G v)=Fintype.card V by simp [reg.triangles_eq]] at tri
  have dg := G.sum_degrees_eq_twice_card_edges
  rw [show (∑ v : V,G.degree v)=Fintype.card V*3 by simp [reg.degree_eq]] at dg
  omega

end TriangleRegular
