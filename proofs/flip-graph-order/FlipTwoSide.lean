import FlipRedLayer
import FlipBlue
import FlipDensity

/-!
# Finite two-sided flip graph with a regular multipartite blue layer

Co-authors and owners: Cole Dexter (@cole-dexter) and GPT 6.2 Astra.
-/

namespace FlipGraph

/-- A graph of order `2*k*t*m` obtained by superposing two-sided red matchings
on regular multipartite blue graphs. The final inequality makes each local
blue ordered-edge count at least two larger than the local red count. -/
theorem exists_twoSide_flip (k t m b r : ℕ)
    (hk : 0 < k) (ht_even : Even t) (ht : 4 ≤ t) (hm : 0 < m)
    (hb : b ≤ (t-1)*m) (hd : (t-1)*m-b ≤ 2*m) (hr : r ≤ k*m)
    (hsize : 2*(r+1) + b*(t*m-b-1) ≤ b*(b+1)) :
    ∃ g : Coloring (TwoSide.Vertex (Fin k) (Fin t) (Fin m)), IsFlip g b r := by
  classical
  let : NeZero (k*m) := ⟨(Nat.mul_pos hk hm).ne'⟩
  obtain ⟨B, sym, irr, lab, deg⟩ := exists_regular_blue t m b ht_even ht hm hb hd
  refine ⟨TwoSide.graph B (@sym) (@lab) finProdFinEquiv hr,
    TwoSide.isFlip B (@sym) (@lab) finProdFinEquiv hr deg ?_⟩
  intro u
  have hdens := regular_closed_density B irr deg u
  simp only [Fintype.card_prod, Fintype.card_fin] at hdens
  have bound : b*(b+1) ≤ orderedEdges B (TwoSide.ownClosed B u) + b*(t*m-b-1) := by
    refine hdens.trans_eq (congrArg (fun c => c + b*(t*m-b-1)) ?_)
    apply congrArg (orderedEdges B)
    ext w
    simp [TwoSide.ownClosed]
  omega

end FlipGraph
