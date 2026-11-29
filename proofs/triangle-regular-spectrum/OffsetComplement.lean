import AbelianRigidity
import CayleyCluster
import SpectrumInducedComplement

/-! Every realization on the fifth band at offset sixteen consists of blocks
whose complementary graphs have regular degrees (5,2). The block at zero
inherits a finite group structure from any Cayley realization. -/
namespace TriangleRegular
open Finset SimpleGraph
open scoped Classical
theorem regular_transport {W : Type*} {F F' : Fintype W} {G J : SimpleGraph W}
    {D : DecidableRel G.Adj} {D' : DecidableRel J.Adj} {r c : ℕ}
    (e : G = J) (h : @IsTriangleRegular W F G D r c) :
    @IsTriangleRegular W F' J D' r c := by
  subst J
  cases Subsingleton.elim F F'
  cases Subsingleton.elim D D'
  exact h

variable {V : Type*} [Fintype V] [DecidableEq V]

theorem offset_sixteen_block (G : SimpleGraph V) [DecidableRel G.Adj] {r c : ℕ}
    (reg : IsTriangleRegular G r c) (band : 2*(r.choose 2-c)+16=5*r)
    (large : 1200≤r) (u : V) :
    let H := cluster (closedRow G) (r+1) u
    H.card=r+6 ∧ IsTriangleRegular (G.induce (H : Set V))ᶜ 5 2 := by
  classical
  obtain ⟨eq,sh⟩ := offset_sixteen_graph G reg band large
  let H := cluster (closedRow G) (r+1) u
  have localShape (v : V) (hv : v∈H) :
      closedRow G v⊆H ∧ (H\closedRow G v).card=5 ∧ H.card=r+6 := by
    have e := sh v
    dsimp only at e
    rw [cluster_eq_of_mem eq hv] at e
    exact e
  exact ⟨(sh u).2.2,induced_complement_five_two G H reg (fun v hv => (localShape v hv).1)
    (fun v hv => (localShape v hv).2.1) band⟩

variable {A : Type*} [AddGroup A] [Fintype A] [DecidableEq A]

/-- A high-degree Cayley realization at offset sixteen forces a
(5,2)-Cayley graph in a subgroup of exactly the prescribed order. -/
theorem offset_sixteen_cayley_subgroup (S : Set A) [DecidablePred (·∈S)] {r c : ℕ}
    (reg : IsTriangleRegular (addCayley S) r c) (band : 2*(r.choose 2-c)+16=5*r)
    (large : 1200≤r) :
    ∃ (B : AddSubgroup A) (T : Finset B), Nat.card B=r+6 ∧
      0∉T ∧ (∀ x∈T,-x∈T) ∧ IsTriangleRegular (addCayley (T : Set B)) 5 2 := by
  classical
  let G := addCayley S
  obtain ⟨eq,_⟩ := offset_sixteen_graph G reg band large
  let B := zeroClusterSubgroup S (r+1) eq
  let K := cluster (closedRow G) (r+1) 0
  have ⟨order,complement⟩ := offset_sixteen_block G reg band large 0
  have card : Nat.card B = K.card := by
    change Nat.card (↥K) = K.card
    rw [Nat.card_eq_fintype_card,Fintype.card_coe]
  have valid : IsTriangleRegular (addCayley (complementaryGenerators S B : Set B)) 5 2 :=
    regular_transport (subgroup_complement_is_cayley S B) complement
  exact ⟨B,complementaryGenerators S B,card.trans order,complementary_generators_zero S B,
    fun _ => complementary_generators_neg S B,valid⟩
end TriangleRegular
