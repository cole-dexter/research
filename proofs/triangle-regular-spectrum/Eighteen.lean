import Nine
import SpectrumTuran
import Mathlib.Data.ZMod.Basic

/-! Abelian Cayley witnesses of degree five and triangle degree two at
every positive multiple of eighteen. Co-authors and owners: Cole Dexter
and GPT 6.2 Astra. -/
namespace TriangleRegular
open Finset SimpleGraph

private theorem regular_cayley_of_counts {B : Type*} [AddCommGroup B] [Fintype B] [DecidableEq B]
    (S : Finset B) (z0 : 0∉S) (neg : ∀ x∈S,-x∈S) (hd : S.card=5)
    (ht : (cayleyZeroTriples S).card=4) : IsTriangleRegular (addCayley (S:Set B)) 5 2 := by
  let G := addCayley (S:Set B)
  have nbr : G.neighborFinset 0 = S := by
    ext x
    rw [G.mem_neighborFinset,normalized_cayley_adj z0 neg,sub_zero]
  have d : G.degree 0 = 5 := by rw [←G.card_neighborFinset_eq_degree,nbr,hd]
  have tr : trianglesAt G 0=2 := by
    have h := cayley_zero_triple_count S z0 neg
    rw [ht] at h
    change 4=2*trianglesAt G 0 at h
    omega
  let E (x : B) : G ≃g G := {
    toEquiv := Equiv.addLeft x
    map_rel_iff' := by
      intro a b
      change G.Adj (x+a) (x+b) ↔ G.Adj a b
      rw [normalized_cayley_adj z0 neg,normalized_cayley_adj z0 neg,add_sub_add_left_eq_sub] }
  have origin (x : B) : E x 0 = x := add_zero x
  exact ⟨fun x => (origin x ▸ (E x).degree_eq 0).trans d,
    fun x => (origin x ▸ trianglesAt_iso (E x) 0).symm.trans tr⟩

section
variable {K L : Type*} [AddCommGroup K] [AddCommGroup L] [Fintype K] [Fintype L]
  [DecidableEq K] [DecidableEq L]

private def liftSet (R : Finset K) : Finset (K×L) := R.image fun x => (x,0)
omit [Fintype K] [Fintype L] [AddCommGroup K] in
private theorem mem_liftSet (R : Finset K) (a : K) (i : L) :
    (a,i) ∈ liftSet R ↔ a∈R ∧ i=0 := by simp [liftSet,eq_comm]

private theorem card_lift_triples (R : Finset K) :
    (cayleyZeroTriples (liftSet (L:=L) R)).card = (cayleyZeroTriples R).card := by
  symm
  refine Finset.card_bij'
    (fun t _ => ((t.1,0),(t.2.1,0),(t.2.2,0))) (fun t _ => (t.1.1,t.2.1.1,t.2.2.1)) ?_ ?_ ?_ ?_
  · rintro ⟨a,b,c⟩ ht
    obtain ⟨ha,hb,hc,eq⟩ := mem_cayleyZeroTriples.mp ht
    apply mem_cayleyZeroTriples.mpr
    exact ⟨(mem_liftSet _ _ _).mpr ⟨ha,rfl⟩,(mem_liftSet _ _ _).mpr ⟨hb,rfl⟩,
      (mem_liftSet _ _ _).mpr ⟨hc,rfl⟩,Prod.ext eq (by simp)⟩
  · rintro ⟨⟨a,i⟩,⟨b,j⟩,⟨c,k⟩⟩ ht
    obtain ⟨ha,hb,hc,eq⟩ := mem_cayleyZeroTriples.mp ht
    exact mem_cayleyZeroTriples.mpr ⟨((mem_liftSet _ _ _).mp ha).1,((mem_liftSet _ _ _).mp hb).1,
      ((mem_liftSet _ _ _).mp hc).1,congrArg Prod.fst eq⟩
  · rintro ⟨a,b,c⟩ _; rfl
  · rintro ⟨⟨a,i⟩,⟨b,j⟩,⟨c,k⟩⟩ ht
    obtain ⟨ha,hb,hc,_⟩ := mem_cayleyZeroTriples.mp ht
    obtain ⟨_,rfl⟩ := (mem_liftSet _ _ _).mp ha
    obtain ⟨_,rfl⟩ := (mem_liftSet _ _ _).mp hb
    obtain ⟨_,rfl⟩ := (mem_liftSet _ _ _).mp hc
    rfl
end

private abbrev Base18 := ZMod 3 × ZMod 3 × ZMod 2
private def rookSet : Finset Base18 := {(1,0,0),(2,0,0),(0,1,0),(0,2,0),(0,0,1)}
private theorem base_0 : 0 ∉ rookSet := by decide +kernel
private theorem base_neg : ∀ x ∈ rookSet, -x ∈ rookSet := by decide +kernel
private theorem base_card : rookSet.card=5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem base_triangles : (cayleyZeroTriples rookSet).card=4 := by decide +kernel

theorem cayley_five_two_eighteen_mul (m : ℕ) (hm : 0<m) :
    ∃ (A : Type) (_ : AddCommGroup A) (_ : Fintype A) (_ : DecidableEq A) (S : Finset A),
      Fintype.card A=18*m ∧ IsTriangleRegular (addCayley (S:Set A)) 5 2 := by
  let : NeZero m := ⟨Nat.ne_of_gt hm⟩
  let S := liftSet (L:=ZMod m) rookSet
  refine ⟨Base18 × ZMod m,inferInstance,inferInstance,inferInstance,S,?_,?_⟩
  · simp [Fintype.card_prod,ZMod.card,Base18]
  apply regular_cayley_of_counts
  · exact fun h => base_0 ((mem_liftSet _ _ _).mp h).1
  · rintro ⟨a,i⟩ h
    obtain ⟨ha,rfl⟩ := (mem_liftSet _ _ _).mp h
    exact (mem_liftSet _ _ _).mpr ⟨base_neg _ ha,neg_zero⟩
  · exact (Finset.card_image_of_injective _ fun a b h => congrArg Prod.fst h).trans base_card
  · exact (card_lift_triples _).trans base_triangles

#print axioms cayley_five_two_eighteen_mul
end TriangleRegular
