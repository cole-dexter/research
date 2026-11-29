import TriangleCliques

/-! Congruence restrictions on the vertex count of a regular triangle-regular graph.
Co-authors and owners: Cole Dexter and GPT 6.2 Astra. -/
namespace TriangleRegular.Small
open Finset SimpleGraph
variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

theorem vertex_triangle_incidence {r c : ℕ} (h : IsTriangleRegular G r c) :
    Fintype.card V*c = 3*(G.cliqueFinset 3).card := by
  classical
  let T := G.cliqueFinset 3
  calc
    Fintype.card V*c = ∑ v : V, trianglesAt G v := by simp [h.triangles_eq]
    _ = ∑ v : V, ∑ t ∈ T, if v∈t then 1 else 0 := by
      apply Finset.sum_congr rfl
      intro v hv
      rw [trianglesAt_eq_cliques]
      simp [T,Finset.sum_boole]
    _ = ∑ t ∈ T, ∑ v : V, if v∈t then 1 else 0 := Finset.sum_comm
    _ = ∑ _t ∈ T, 3 := by
      apply sum_congr rfl
      intro t ht
      have card : t.card=3 := (G.mem_cliqueFinset_iff.mp ht).2
      simp [card]
    _ = 3*(G.cliqueFinset 3).card := by simp [T,mul_comm]

theorem order_arithmetic {r c : ℕ} (nonempty : Nonempty V) (h : IsTriangleRegular G r c) :
    r<Fintype.card V ∧ 2∣Fintype.card V*r ∧ 3∣Fintype.card V*c := by
  obtain ⟨v⟩ := nonempty
  refine ⟨(h.degree_eq v) ▸ G.degree_lt_card_verts v, ?_,⟨_,vertex_triangle_incidence G h⟩⟩
  refine ⟨G.edgeFinset.card,?_⟩
  simpa [h.degree_eq] using G.sum_degrees_eq_twice_card_edges

end TriangleRegular.Small
