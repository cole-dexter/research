import TriangleGraph
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

/-! Bit-row certificates for the ordinary degree and the number of triangles at each vertex.
Co-authors and owners: Cole Dexter and GPT 6.2 Astra. -/
namespace TriangleRegular.Small
open Finset SimpleGraph

def rowSet {n : ℕ} (rows : Fin n → ℕ) (v : Fin n) : Finset (Fin n) :=
  univ.filter (fun w => (rows v).testBit w.val)

def encodedGraph {n : ℕ} (rows : Fin n → ℕ)
    (sym : ∀ u v, (rows u).testBit v.val = (rows v).testBit u.val)
    (loop : ∀ v, (rows v).testBit v.val = false) : SimpleGraph (Fin n) where
  Adj u v := (rows u).testBit v.val = true
  symm := ⟨fun _ _ h => (sym _ _).symm.trans h⟩
  loopless := ⟨fun v h => Bool.noConfusion ((loop v).symm.trans h)⟩

instance {n : ℕ} (rows : Fin n → ℕ) (sym loop) : DecidableRel (encodedGraph rows sym loop).Adj :=
  fun _ _ => inferInstanceAs (Decidable (_ = true))

theorem regular_of_rows {n : ℕ} (rows : Fin n → ℕ) (sym loop) (r c : ℕ)
    (degrees : ∀ v, (rowSet rows v).card=r)
    (common : ∀ v, ∑ u ∈ rowSet rows v, ((rowSet rows u) ∩ (rowSet rows v)).card=2*c) :
    IsTriangleRegular (encodedGraph rows sym loop) r c := by
  let G := encodedGraph rows sym loop
  have neighbors (v : Fin n) : G.neighborFinset v = rowSet rows v := by
    ext u; rw [G.mem_neighborFinset]; simp [G,rowSet,encodedGraph]
  refine ⟨fun v => ?_,fun v => ?_⟩
  · exact (G.card_neighborFinset_eq_degree v).symm.trans ((congrArg Finset.card (neighbors v)).trans (degrees v))
  · have a := sum_common G v
    simp only [neighbors] at a
    exact Nat.eq_of_mul_eq_mul_left (by decide : 0<2) (a.symm.trans (common v))

/-- A finite diameter-two certificate establishes connectedness. -/
theorem connected_of_rows {n : ℕ} [NeZero n] (rows : Fin n → ℕ) (sym loop)
    (near : ∀ u v : Fin n, u=v ∨ v∈rowSet rows u ∨ ∃ w : Fin n, w∈rowSet rows u ∧ v∈rowSet rows w) :
    (encodedGraph rows sym loop).Connected := by
  let G := encodedGraph rows sym loop
  have adj {u v : Fin n} (e : v∈rowSet rows u) : G.Adj u v := (mem_filter.mp e).2
  constructor
  intro u v
  rcases near u v with he|direct|⟨w,first,second⟩
  · subst v; exact .refl _
  · exact (adj direct).reachable
  · exact (adj first).reachable.trans (adj second).reachable

end TriangleRegular.Small
