import TriangleGraph
import Mathlib.Combinatorics.SimpleGraph.Cayley
import Mathlib.Tactic.Group

/-! Four ordered product-one triples in an inverse-stable zero-free connection
set force four distinct nonidentity elements of order three. -/
namespace TriangleRegular
open Finset SimpleGraph
variable {B : Type*} [Group B] [Fintype B] [DecidableEq B]

def cayleyProductTriples (S : Finset B) : Finset (B×B×B) :=
  univ.filter fun t => t.1∈S ∧ t.2.1∈S ∧ t.2.2∈S ∧ t.1*t.2.1*t.2.2=1

theorem mem_cayleyProductTriples {S : Finset B} {a b c : B} :
    (a,b,c)∈cayleyProductTriples S ↔ a∈S ∧ b∈S ∧ c∈S ∧ a*b*c=1 := by simp [cayleyProductTriples]

omit [Fintype B] [DecidableEq B] in
theorem normalized_mul_cayley_adj {S : Finset B} (one : 1∉S) (inv : ∀ x∈S, x⁻¹∈S) (u v : B) :
    (mulCayley (S:Set B)).Adj u v ↔ u⁻¹*v∈S := by
  rw [mulCayley_adj]
  constructor
  · rintro ⟨_,h|h⟩
    · exact h
    · simpa using inv _ h
  · intro h
    refine ⟨?_,Or.inl h⟩
    rintro rfl
    exact one (by simpa using h)

theorem cayley_product_triple_count (S : Finset B) (one : 1∉S) (inv : ∀ x∈S, x⁻¹∈S) :
    (cayleyProductTriples S).card = 2*trianglesAt (mulCayley (S:Set B)) 1 := by
  let G := mulCayley (S:Set B)
  let N := G.neighborFinset 1
  have inN (a : B) : a∈N ↔ a∈S := by
    change a∈G.neighborFinset 1 ↔ _
    rw [G.mem_neighborFinset,normalized_mul_cayley_adj one inv,inv_one,one_mul]
  let row (a : B) := G.neighborFinset a ∩ N
  let T : Finset (Σ _ : B, B) := N.sigma row
  have ct : T.card=2*trianglesAt G 1 := by
    rw [show T.card=∑ a∈N,(row a).card from card_sigma N row]
    exact sum_common G 1
  refine Eq.trans ?_ ct
  refine card_bij' (s:=cayleyProductTriples S) (t:=T)
    (fun t _ => ⟨t.1,t.1*t.2.1⟩) (fun a _ => (a.1,a.1⁻¹*a.2,a.2⁻¹)) ?_ ?_ ?_ ?_
  · rintro ⟨a,b,c⟩ h
    obtain ⟨ha,hb,hc,eq⟩ := mem_cayleyProductTriples.mp h
    have prod_mem : a*b∈S := (eq_inv_of_mul_eq_one_left eq) ▸ inv _ hc
    apply mem_sigma.mpr
    refine ⟨(inN _).mpr ha,mem_inter.mpr ⟨?_,(inN _).mpr prod_mem⟩⟩
    rw [G.mem_neighborFinset,normalized_mul_cayley_adj one inv]
    simpa using hb
  · rintro ⟨a,b⟩ h
    obtain ⟨ha,hr⟩ := mem_sigma.mp h
    obtain ⟨hab,hb⟩ := mem_inter.mp hr
    apply mem_cayleyProductTriples.mpr
    exact ⟨(inN _).mp ha,(normalized_mul_cayley_adj one inv _ _).mp ((G.mem_neighborFinset _ _).mp hab),
      inv _ ((inN _).mp hb),by group⟩
  · rintro ⟨a,b,c⟩ h
    obtain ⟨_,_,_,eq⟩ := mem_cayleyProductTriples.mp h
    have t : (a*b)⁻¹=c := by rw [eq_inv_of_mul_eq_one_left eq,inv_inv]
    simp [t]
  · rintro ⟨a,b⟩ _; simp

private def rotate {U : Type*} (t : U×U×U) : U×U×U := (t.2.1,t.2.2,t.1)

private theorem rotate_mem {S : Finset B} {t : B×B×B} (ht : t∈cayleyProductTriples S) :
    rotate t∈cayleyProductTriples S := by
  obtain ⟨a,b,c⟩ := t
  obtain ⟨ha,hb,hc,prod⟩ := mem_cayleyProductTriples.mp ht
  refine mem_cayleyProductTriples.mpr ⟨hb,hc,ha,?_⟩
  have h : b*c=a⁻¹ := eq_inv_of_mul_eq_one_right (by rwa [←mul_assoc])
  rw [h,inv_mul_cancel]

private theorem all_diagonal {S : Finset B} (one : 1∉S) (inv : ∀ x∈S,x⁻¹∈S)
    (four : (cayleyProductTriples S).card=4) {a b c : B} (inT : (a,b,c)∈cayleyProductTriples S) : a=b ∧ b=c := by
  by_contra bad
  let O : Finset (B×B×B) := {(a,b,c),(b,c,a),(c,a,b)}
  have neq1 : (a,b,c)≠(b,c,a) := by
    intro h
    simp only [Prod.mk.injEq] at h
    exact bad (by grind only)
  have neq2 : (a,b,c)≠(c,a,b) := by
    intro h
    simp only [Prod.mk.injEq] at h
    exact bad (by grind only)
  have neq3 : (b,c,a)≠(c,a,b) := by
    intro h
    simp only [Prod.mk.injEq] at h
    exact bad (by grind only)
  have size : O.card=3 := by
    rw [show O = insert (a,b,c) (insert (b,c,a) {(c,a,b)}) from rfl,
      card_insert_of_notMem (by simp only [mem_insert,mem_singleton]; tauto),
      card_insert_of_notMem (by simpa only [mem_singleton]),card_singleton]
  have sub : O ⊆ cayleyProductTriples S := by
    intro t ht
    simp only [O,mem_insert,mem_singleton] at ht
    rcases ht with rfl|rfl|rfl
    · exact inT
    · exact rotate_mem inT
    · exact rotate_mem (rotate_mem inT)
  have single : (cayleyProductTriples S\O).card=1 := by rw [card_sdiff_of_subset sub,four,size]
  obtain ⟨d,ds⟩ := card_eq_one.mp single
  have hd : d∈cayleyProductTriples S\O := ds ▸ mem_singleton_self _
  have pred (t : B×B×B) (h : rotate t∈O) : t∈O := by
    have e : rotate (rotate (rotate t))=t := rfl
    rw [←e]
    simp only [O,mem_insert,mem_singleton] at h ⊢
    rcases h with h|h|h <;> rw [h]
    · exact Or.inr (Or.inr rfl)
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
  have rd : rotate d∈cayleyProductTriples S\O :=
    mem_sdiff.mpr ⟨rotate_mem (mem_sdiff.mp hd).1,fun h => (mem_sdiff.mp hd).2 (pred _ h)⟩
  rw [ds,mem_singleton] at rd
  obtain ⟨x,v,w⟩ := d
  have h₁ : v=x := congrArg Prod.fst rd
  have h₂ : w=v := congrArg (fun t : B×B×B => t.2.1) rd
  subst w
  subst v
  obtain ⟨hx,_,_,cube⟩ := mem_cayleyProductTriples.mp (mem_sdiff.mp hd).1
  have hi : (x⁻¹,x⁻¹,x⁻¹)∈cayleyProductTriples S := by
    refine mem_cayleyProductTriples.mpr ⟨inv _ hx,inv _ hx,inv _ hx,?_⟩
    simpa only [mul_inv_rev,inv_one,mul_assoc] using congrArg Inv.inv cube
  have ni : (x⁻¹,x⁻¹,x⁻¹)∉O := by
    simp only [O,mem_insert,mem_singleton,Prod.mk.injEq]
    grind only
  have invd := mem_sdiff.mpr ⟨hi,ni⟩
  rw [ds,mem_singleton] at invd
  have invx : x⁻¹=x := congrArg Prod.fst invd
  have sq : x*x=1 := by nth_rw 1 [←invx]; exact inv_mul_cancel x
  rw [sq,one_mul] at cube
  exact one (cube ▸ hx)

theorem four_order_three_of_two_triangles (S : Finset B) (one : 1∉S)
    (inv : ∀ x∈S,x⁻¹∈S) (two : trianglesAt (mulCayley (S:Set B)) 1=2) :
    4 ≤ (univ.filter (fun x : B => x≠1 ∧ x^3=1)).card := by
  have four : (cayleyProductTriples S).card=4 := by rw [cayley_product_triple_count S one inv,two]
  rw [←four]
  apply card_le_card_of_injOn (f:=fun t : B×B×B => t.1)
  · rintro ⟨a,b,c⟩ h
    obtain ⟨rfl,rfl⟩ := all_diagonal one inv four h
    obtain ⟨ha,_,_,cube⟩ := mem_cayleyProductTriples.mp h
    exact mem_filter.mpr ⟨mem_univ _,fun e => one (e ▸ ha),by simpa [pow_succ] using cube⟩
  · rintro ⟨a,b,c⟩ h ⟨d,e,f⟩ j eq
    obtain ⟨rfl,rfl⟩ := all_diagonal one inv four h
    obtain ⟨rfl,rfl⟩ := all_diagonal one inv four j
    change a=d at eq
    subst d
    rfl
end TriangleRegular
