import RowCertificate
import Mathlib.Data.Fintype.Prod

/-! A five-regular graph with two triangles per vertex and its disjoint unions.
Co-authors and owners: Cole Dexter and GPT 6.2 Astra. -/
namespace TriangleRegular.Separation
open Finset SimpleGraph TriangleRegular.Small

/-- Edges of the three-cube, lexicographically ordered by their endpoints.
Two edges are joined if they meet or if one is the antipodal image of the other. -/
def seedRows (v : Fin 12) : ℕ :=
  #[2078,1125,899,689,1353,458,2610,3116,1588,2380,2450,1729][v.val]!

private theorem symmetricSeed : ∀ u v : Fin 12,
    (seedRows u).testBit v.val = (seedRows v).testBit u.val := by decide +kernel
private theorem looplessSeed : ∀ v : Fin 12, (seedRows v).testBit v.val = false := by decide +kernel

abbrev seedGraph := encodedGraph seedRows symmetricSeed looplessSeed

theorem seed_parameters : IsTriangleRegular seedGraph 5 2 := by
  apply regular_of_rows <;> decide +kernel

variable {I B : Type*} [Fintype I] [Fintype B] [DecidableEq I] [DecidableEq B]

/-- The disjoint union of copies of a graph, indexed by I. -/
def copies (I : Type*) (G : SimpleGraph B) : SimpleGraph (I × B) where
  Adj x y := x.1=y.1 ∧ G.Adj x.2 y.2
  symm := ⟨fun _ _ h => ⟨h.1.symm,h.2.symm⟩⟩
  loopless := ⟨fun _ h => G.loopless.irrefl _ h.2⟩

instance (G : SimpleGraph B) [DecidableRel G.Adj] : DecidableRel (copies I G).Adj :=
  fun x y => inferInstanceAs (Decidable (x.1=y.1 ∧ G.Adj x.2 y.2))

private def embed (i : I) : B ↪ I × B :=
  ⟨(i, ·), fun _ _ h => congrArg Prod.snd h⟩

omit [DecidableEq B] in
private theorem copy_neighbors (G : SimpleGraph B) [DecidableRel G.Adj] (i : I) (v : B) :
    (copies I G).neighborFinset (i,v) = (G.neighborFinset v).map (embed i) := by
  ext ⟨j,w⟩
  rw [SimpleGraph.mem_neighborFinset,Finset.mem_map]
  change i=j ∧ G.Adj v w ↔ ∃ z ∈ G.neighborFinset v, (i,z)=(j,w)
  simp only [Prod.mk.injEq,SimpleGraph.mem_neighborFinset]
  constructor
  · rintro ⟨rfl,h⟩
    exact ⟨w,h,rfl,rfl⟩
  · rintro ⟨z,h,rfl,rfl⟩
    exact ⟨rfl,h⟩

theorem copies_parameters (G : SimpleGraph B) [DecidableRel G.Adj]
    {r c : ℕ} (reg : IsTriangleRegular G r c) : IsTriangleRegular (copies I G) r c := by
  constructor
  · rintro ⟨i,v⟩
    rw [← card_neighborFinset_eq_degree,copy_neighbors,card_map,card_neighborFinset_eq_degree]
    exact reg.degree_eq v
  · rintro ⟨i,v⟩
    have a := sum_common (copies I G) (i,v)
    have b := sum_common G v
    rw [copy_neighbors, sum_map] at a
    change (∑ u ∈ G.neighborFinset v, ((copies I G).neighborFinset (i,u) ∩
      (G.neighborFinset v).map (embed i)).card) = _ at a
    simp_rw [copy_neighbors,← Finset.map_inter,Finset.card_map] at a
    rw [reg.triangles_eq] at b
    exact Nat.eq_of_mul_eq_mul_left (by decide : 0<2) (a.symm.trans b)

theorem sparse_parameters (m : ℕ) : IsTriangleRegular (copies (Fin m) seedGraph) 5 2 :=
  copies_parameters seedGraph seed_parameters

#print axioms sparse_parameters
end TriangleRegular.Separation
