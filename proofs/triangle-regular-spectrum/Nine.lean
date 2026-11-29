import TriangleGraph
import Mathlib.Combinatorics.SimpleGraph.Cayley
import Mathlib.GroupTheory.PGroup
import Mathlib.Tactic.Abel

/-! Two triangles at the origin of a finite abelian Cayley graph force 9 to
divide its order. Co-authors and owners: Cole Dexter and GPT 6.2 Astra. -/
namespace TriangleRegular
open Finset
variable {B : Type*} [AddCommGroup B] [Fintype B] [DecidableEq B]

def cayleyZeroTriples (S : Finset B) : Finset (B×B×B) :=
  Finset.univ.filter fun t => t.1∈S ∧ t.2.1∈S ∧ t.2.2∈S ∧ t.1+t.2.1+t.2.2=0

theorem mem_cayleyZeroTriples {S : Finset B} {a b c : B} :
    (a,b,c)∈cayleyZeroTriples S ↔ a∈S ∧ b∈S ∧ c∈S ∧ a+b+c=0 := by simp [cayleyZeroTriples]

private theorem distinct_six {S : Finset B} {a b c : B}
    (ha:a∈S) (hb:b∈S) (hc:c∈S) (eq:a+b+c=0) (ab:a≠b) (ac:a≠c) (bc:b≠c) :
    6 ≤ (cayleyZeroTriples S).card := by
  let T : Finset (B×B×B) := {(a,b,c),(a,c,b),(b,a,c),(b,c,a),(c,a,b),(c,b,a)}
  have sub : T ⊆ cayleyZeroTriples S := by
    intro t ht
    simp only [T,Finset.mem_insert,Finset.mem_singleton] at ht
    rcases ht with rfl|rfl|rfl|rfl|rfl|rfl <;>
      simp only [mem_cayleyZeroTriples,ha,hb,hc,true_and] <;> simpa [add_comm,add_left_comm,add_assoc] using eq
  have ct : T.card=6 := by
    simp [T,ab,ac,bc,Ne.symm ab,Ne.symm ac,Ne.symm bc]
  exact ct ▸ Finset.card_le_card sub

private theorem repeated_six {S : Finset B} (z0 : 0∉S) (neg : ∀ x∈S, -x∈S) {a b : B}
    (ha:a∈S) (hb:b∈S) (eq:a+a+b=0) (ab:a≠b) : 6 ≤ (cayleyZeroTriples S).card := by
  have na := neg a ha
  have nb := neg b hb
  have aa : a≠-a := by
    intro h
    have x : a+a=0 := (congrArg (a+·) h).trans (add_neg_cancel a)
    rw [x,zero_add] at eq
    exact z0 (eq ▸ hb)
  have an : a≠-b := by
    intro h
    have x : a+b=0 := by rw [h,neg_add_cancel]
    rw [add_assoc,x,add_zero] at eq
    exact z0 (eq ▸ ha)
  have bn : b≠-a := by intro h; exact an (by simp [h])
  have eq' : -a+-a+-b=0 := by simpa only [neg_add_rev,neg_zero,add_comm,add_left_comm,add_assoc] using congrArg Neg.neg eq
  let T : Finset (B×B×B) := {(a,a,b),(a,b,a),(b,a,a),(-a,-a,-b),(-a,-b,-a),(-b,-a,-a)}
  have sub : T ⊆ cayleyZeroTriples S := by
    intro t ht
    simp only [T,Finset.mem_insert,Finset.mem_singleton] at ht
    rcases ht with rfl|rfl|rfl|rfl|rfl|rfl <;>
      simp only [mem_cayleyZeroTriples,ha,hb,na,nb,true_and] <;>
      first | simpa [add_comm,add_left_comm,add_assoc] using eq | simpa [add_comm,add_left_comm,add_assoc] using eq'
  have ct : T.card=6 := by
    simp [T,ab,aa,an,bn,Ne.symm ab]
  exact ct ▸ Finset.card_le_card sub

private theorem all_constant {S : Finset B} (z0 : 0∉S) (neg : ∀ x∈S, -x∈S)
    (four : (cayleyZeroTriples S).card=4) {a b c : B} (mem : (a,b,c)∈cayleyZeroTriples S) : a=b ∧ b=c := by
  obtain ⟨ha,hb,hc,eq⟩ := mem_cayleyZeroTriples.mp mem
  by_contra h
  suffices 6≤(cayleyZeroTriples S).card by omega
  by_cases ab:a=b
  · subst b
    exact repeated_six z0 neg ha hc eq (by simpa using h)
  by_cases bc:b=c
  · subst c
    exact repeated_six z0 neg hb ha (by simpa [add_comm,add_left_comm,add_assoc] using eq) (Ne.symm ab)
  by_cases ac:a=c
  · subst c
    exact repeated_six z0 neg ha hb (by simpa [add_comm,add_left_comm,add_assoc] using eq) ab
  exact distinct_six ha hb hc eq ab ac bc

private theorem nine_of_four {S : Finset B} (z0 : 0∉S) (neg : ∀ x∈S, -x∈S)
    (four : (cayleyZeroTriples S).card=4) : 9 ∣ Fintype.card B := by
  let H : AddSubgroup B := {
    carrier := {x | (3:ℕ) • x=0}
    zero_mem' := by simp
    add_mem' := by
      intro a b ha hb
      change (3:ℕ) • a = 0 at ha
      change (3:ℕ) • b = 0 at hb
      change (3:ℕ) • (a+b) = 0
      rw [smul_add,ha,hb,add_zero]
    neg_mem' := by
      intro a ha
      change (3:ℕ) • a = 0 at ha
      change (3:ℕ) • (-a) = 0
      rw [smul_neg,ha,neg_zero] }
  have tp (a b c : B) (h : (a,b,c)∈cayleyZeroTriples S) : a∈H := by
    obtain ⟨rfl,rfl⟩ := all_constant z0 neg four h
    change (3:ℕ) • a = 0
    rw [three_nsmul]
    simpa [add_assoc] using (mem_cayleyZeroTriples.mp h).2.2.2
  let embed (t : ↥(cayleyZeroTriples S)) : H := ⟨t.val.1,tp t.val.1 t.val.2.1 t.val.2.2 t.property⟩
  have inj : Function.Injective embed := by
    rintro ⟨⟨a,b,c⟩,h⟩ ⟨⟨d,e,f⟩,h'⟩ eq
    obtain ⟨rfl,rfl⟩ := all_constant z0 neg four h
    obtain ⟨rfl,rfl⟩ := all_constant z0 neg four h'
    have eq' : a=d := congrArg Subtype.val eq
    subst d
    rfl
  have lb := Nat.card_le_card_of_injective embed inj
  rw [Nat.card_eq_fintype_card (α:=↥(cayleyZeroTriples S)),Fintype.card_coe,four] at lb
  have pgroup : IsPGroup 3 (Multiplicative H) := by
    intro x
    refine ⟨1,?_⟩
    change (3:ℕ) • Multiplicative.toAdd x = 0
    apply Subtype.ext
    exact (Multiplicative.toAdd x).property
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  obtain ⟨k,ord⟩ := pgroup.exists_card_eq
  change Nat.card H = 3^k at ord
  have k2 : 2≤k := by
    by_contra h
    have hk : k=0 ∨ k=1 := by omega
    rw [ord] at lb
    rcases hk with rfl|rfl <;> norm_num at lb
  have dd : 9 ∣ Nat.card H := ord ▸ pow_dvd_pow 3 k2
  simpa [Nat.card_eq_fintype_card] using dd.trans H.card_addSubgroup_dvd_card

omit [Fintype B] [DecidableEq B] in
theorem normalized_cayley_adj {S : Finset B} (z0 : 0∉S) (neg : ∀ x∈S, -x∈S) (a b : B) :
    (SimpleGraph.addCayley (S:Set B)).Adj a b ↔ b-a∈S := by
  rw [SimpleGraph.addCayley_adj]
  constructor
  · rintro ⟨_,h|h⟩
    · simpa [sub_eq_add_neg,add_comm] using h
    · simpa [sub_eq_add_neg,add_comm] using neg _ h
  · intro h
    refine ⟨?_,Or.inl (by simpa [sub_eq_add_neg,add_comm] using h)⟩
    rintro rfl
    exact z0 (by simpa using h)

theorem cayley_zero_triple_count (S : Finset B) (z0 : 0∉S) (neg : ∀ x∈S, -x∈S) :
    (cayleyZeroTriples S).card = 2 * trianglesAt (SimpleGraph.addCayley (S:Set B)) 0 := by
  let G := SimpleGraph.addCayley (S:Set B)
  let N := G.neighborFinset 0
  have memN (a : B) : a∈N ↔ a∈S := by
    change a ∈ G.neighborFinset 0 ↔ _
    rw [G.mem_neighborFinset,normalized_cayley_adj z0 neg,sub_zero]
  let row (a : B) := G.neighborFinset a ∩ N
  let T : Finset (Σ _ : B, B) := N.sigma row
  have countT : T.card=2*trianglesAt G 0 := by
    rw [show T.card = ∑ a∈N,(row a).card from Finset.card_sigma N row]
    exact sum_common G 0
  refine Eq.trans ?_ countT
  refine Finset.card_bij' (s:=cayleyZeroTriples S) (t:=T)
    (fun t _ => ⟨t.1,t.1+t.2.1⟩) (fun u _ => (u.1,u.2-u.1,-u.2)) ?_ ?_ ?_ ?_
  · rintro ⟨a,b,c⟩ h
    obtain ⟨ha,hb,hc,eq⟩ := mem_cayleyZeroTriples.mp h
    have sum_mem : a+b∈S := by
      have t : a+b = -c := eq_neg_of_add_eq_zero_left eq
      exact t ▸ neg _ hc
    apply Finset.mem_sigma.mpr
    refine ⟨(memN _).mpr ha,Finset.mem_inter.mpr ⟨?_,(memN _).mpr sum_mem⟩⟩
    rw [G.mem_neighborFinset,normalized_cayley_adj z0 neg]
    simpa using hb
  · rintro ⟨a,t⟩ h
    obtain ⟨ha,hs⟩ := Finset.mem_sigma.mp h
    obtain ⟨at',ht⟩ := Finset.mem_inter.mp hs
    apply mem_cayleyZeroTriples.mpr
    refine ⟨(memN _).mp ha,(normalized_cayley_adj z0 neg _ _).mp ((G.mem_neighborFinset _ _).mp at'),
      neg _ ((memN _).mp ht),?_⟩
    abel
  · rintro ⟨a,b,c⟩ h
    obtain ⟨_,_,_,eq⟩ := mem_cayleyZeroTriples.mp h
    have t : -(a+b)=c := (eq_neg_of_add_eq_zero_left eq).symm ▸ neg_neg c
    simp [t]
  · rintro ⟨a,t⟩ _
    simp

/-- A finite abelian Cayley graph with just two triangles at the identity
has group order divisible by nine. -/
theorem cayley_two_triangles_nine_dvd (S : Finset B) (z0 : 0∉S) (neg : ∀ x∈S, -x∈S)
    (ht : trianglesAt (SimpleGraph.addCayley (S:Set B)) 0 = 2) : 9 ∣ Fintype.card B := by
  apply nine_of_four z0 neg
  rw [cayley_zero_triple_count S z0 neg,ht]

#print axioms cayley_two_triangles_nine_dvd
end TriangleRegular
