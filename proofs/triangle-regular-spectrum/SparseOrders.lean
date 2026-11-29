import SparseCopies
import SmallOrder
import Mathlib.Combinatorics.SimpleGraph.Sum
import Mathlib.Data.Fintype.Sum

/-! Vertex orders of sparse (5,2) graphs and constructions of all admissible
orders at least twelve. Co-authors and owners: Cole Dexter and GPT 6.2 Astra. -/
namespace TriangleRegular.Separation
open Finset SimpleGraph TriangleRegular.Small
variable {A B : Type*} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]

theorem six_dvd_of_five_two (G : SimpleGraph A) [DecidableRel G.Adj]
    (reg : IsTriangleRegular G 5 2) : 6 ∣ Fintype.card A := by
  by_cases h : Nonempty A
  · obtain ⟨_,he,ht⟩ := order_arithmetic G h reg
    omega
  · have : IsEmpty A := not_nonempty_iff.mp h
    simp

private theorem from_embedding (G : SimpleGraph A) (H : SimpleGraph B)
    [DecidableRel G.Adj] [DecidableRel H.Adj] {r c : ℕ}
    (reg : IsTriangleRegular G r c) (f : A ↪ B)
    (neighbors : ∀ v, H.neighborFinset (f v) = (G.neighborFinset v).map f) (v : A) :
    H.degree (f v)=r ∧ trianglesAt H (f v)=c := by
  constructor
  · rw [← card_neighborFinset_eq_degree,neighbors,card_map,card_neighborFinset_eq_degree]
    exact reg.degree_eq v
  · have a := sum_common H (f v)
    have b := sum_common G v
    rw [neighbors,Finset.sum_map] at a
    simp_rw [neighbors,← map_inter,card_map] at a
    rw [reg.triangles_eq] at b
    omega

instance sumDecision (G : SimpleGraph A) (H : SimpleGraph B) [DecidableRel G.Adj] [DecidableRel H.Adj] :
    DecidableRel (G.sum H).Adj
  | .inl x, .inl y => inferInstanceAs (Decidable (G.Adj x y))
  | .inr x, .inr y => inferInstanceAs (Decidable (H.Adj x y))
  | .inl _, .inr _ | .inr _, .inl _ => isFalse (by simp)

attribute [-instance] SimpleGraph.instLocallyFiniteSumSumOfDecidableEq in
theorem sum_parameters (G : SimpleGraph A) (H : SimpleGraph B)
    [DecidableRel G.Adj] [DecidableRel H.Adj] {r c : ℕ}
    (p : IsTriangleRegular G r c) (q : IsTriangleRegular H r c) :
    IsTriangleRegular (G.sum H) r c := by
  classical
  let J := G.sum H
  have all (v : A ⊕ B) : J.degree v=r ∧ trianglesAt J v=c := by
    cases v with
    | inl a =>
      apply from_embedding G J p Function.Embedding.inl _ a
      intro v; ext z
      rw [SimpleGraph.mem_neighborFinset]
      cases z <;> simp [J,SimpleGraph.mem_neighborFinset]
    | inr b =>
      apply from_embedding H J q Function.Embedding.inr _ b
      intro v; ext z
      rw [SimpleGraph.mem_neighborFinset]
      cases z <;> simp [J,SimpleGraph.mem_neighborFinset]
  exact ⟨fun v => (all v).1,fun v => (all v).2⟩

/-- Cartesian product of cliques on 3, 3 and 2 vertices in lexicographic order. -/
def seedRows18 (v : Fin 18) : ℕ :=
  #[4182,8361,16665,33318,66597,133146,5505,10818,17988,35208,67920,132768,
    90177,168066,102660,156168,152592,108576][v.val]!
private theorem sym18 : ∀ u v : Fin 18, (seedRows18 u).testBit v.val=(seedRows18 v).testBit u.val := by decide +kernel
private theorem loop18 : ∀ v : Fin 18, (seedRows18 v).testBit v.val=false := by decide +kernel
abbrev seed18 := encodedGraph seedRows18 sym18 loop18
theorem seed18_parameters : IsTriangleRegular seed18 5 2 := by
  apply regular_of_rows <;> decide +kernel

/-- Every multiple of six of order at least twelve supports a (5,2) graph. -/
theorem sparse_realization (n : ℕ) (hn : 12≤n) (hs : 6∣n) :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (G : SimpleGraph V) (_ : DecidableRel G.Adj),
      Fintype.card V = n ∧ IsTriangleRegular G 5 2 := by
  classical
  by_cases he : n%12=0
  · let m := n/12
    refine ⟨Fin m × Fin 12,inferInstance,inferInstance,copies (Fin m) seedGraph,inferInstance,?_,sparse_parameters m⟩
    simp [m]; omega
  · let m := (n-18)/12
    let H := copies (Fin m) seedGraph
    refine ⟨(Fin m × Fin 12) ⊕ Fin 18,inferInstance,inferInstance,H.sum seed18,inferInstance,?_,sum_parameters H seed18 (sparse_parameters m) seed18_parameters⟩
    simp [m]; omega

#print axioms six_dvd_of_five_two
#print axioms sparse_realization
end TriangleRegular.Separation
