import SpectrumTuran

/-! Graph realization over a nonempty finite labeled vertex set. -/
namespace TriangleRegular.FirstOffset
open SimpleGraph

def Realized (r c : ℕ) : Prop := by
  classical exact ∃ n : ℕ, ∃ G : SimpleGraph (Fin (n+1)), IsTriangleRegular G r c

theorem realize {V : Type*} [Fintype V] [Nonempty V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {r c : ℕ}
    (h : IsTriangleRegular G r c) : Realized r c := by
  classical
  have nn := Fintype.card_pos (α:=V)
  let n := Fintype.card V-1
  have card : Fintype.card V=n+1 := by dsimp [n]; omega
  let J := G.overFin card
  let iso : J ≃g G := (G.overFinIso card).symm
  refine ⟨n,J,?_,?_⟩
  · intro v
    exact (iso.degree_eq v).symm.trans (h.degree_eq _)
  · intro v
    exact (trianglesAt_iso iso v).trans (h.triangles_eq _)

end TriangleRegular.FirstOffset
