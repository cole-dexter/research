import Mathlib.Combinatorics.SimpleGraph.CompleteMultipartite
import Mathlib.Data.Fintype.EquivFin

/-! Equal nonadjacency classes give an explicit isomorphism to a complete equipartite graph.
Co-authors and owners: Cole Dexter and GPT 6.2 Astra. -/
namespace TriangleRegular
open Finset SimpleGraph
variable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Recognize a complete equipartite graph from transitivity of nonadjacency and a uniform
nonneighbor count, with vertices themselves included among their nonneighbors. -/
theorem equipartite_of_nonadjacency (t : ℕ) (parts : G.IsCompleteMultipartite)
    (size : ∀ x, (univ.filter (fun y => ¬G.Adj x y)).card = t) :
    ∃ m : ℕ, Fintype.card V = m*t ∧ Nonempty (G ≃g completeEquipartiteGraph m t) := by
  classical
  let I := Quotient parts.setoid
  let : Fintype I := Fintype.ofFinite I
  let Z (i : I) := {x // parts.setoid.r i.out x}
  have hz (i : I) : Fintype.card (Z i) = t := by
    calc
      Fintype.card (Z i) = Fintype.card {x // ¬G.Adj i.out x} :=
        Fintype.card_congr (show Z i ≃ {x // ¬G.Adj i.out x} from Equiv.refl _)
      _ = _ := by rw [Fintype.card_subtype]; exact size i.out
  let B (i : I) : Z i ≃ Fin t := Fintype.equivFinOfCardEq (hz i)
  let J : I ≃ Fin (Fintype.card I) := Fintype.equivFin I
  let E : (Σ i : I, Z i) ≃ (Fin (Fintype.card I) × Fin t) :=
    (Equiv.sigmaEquivProdOfEquiv B).trans (Equiv.prodCongr J (Equiv.refl _))
  let e : completeMultipartiteGraph Z ≃g completeEquipartiteGraph (Fintype.card I) t :=
    { toEquiv := E
      map_rel_iff' := by
        intro a b
        change J a.1 ≠ J b.1 ↔ a.1 ≠ b.1
        exact J.injective.ne_iff }
  let iso : G ≃g completeEquipartiteGraph (Fintype.card I) t := parts.iso.trans e
  exact ⟨_,by simpa using Fintype.card_congr iso.toEquiv,⟨iso⟩⟩

end TriangleRegular
