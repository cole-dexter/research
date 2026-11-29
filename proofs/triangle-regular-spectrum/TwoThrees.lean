import Mathlib.Algebra.Group.TypeTags.Finite
import GroupTriples
import SpectrumTuran
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.OrderOfElement

/-! Two distinct subgroups of order three, with an independent involution,
give a degree-five Cayley graph with triangle degree two. -/
namespace TriangleRegular
open Finset SimpleGraph

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G]

private theorem const_triple_of_three {H : Type*} [Group H] [Fintype H]
    (hc : Fintype.card H=3) (a b c : H) (ha : a≠1) (hb : b≠1) (hz : c≠1)
    (eq : a*b*c=1) : a=b ∧ b=c := by
  classical
  have cube (x:H) : x*x*x=1 := by
    have e : x ^ Fintype.card H = 1 := pow_card_eq_one
    simpa [hc,pow_succ] using e
  have same (x y z:H) (hx:x≠1) (hy:y≠1) (hne:z≠1) (e:x*y*z=1) : x=y := by
    by_contra hxy
    have cover : ({1,x,y}:Finset H)=univ := by
      apply eq_univ_of_card
      rw [card_insert_of_notMem (by simp [Ne.symm hx,Ne.symm hy]),card_insert_of_notMem (by simpa),card_singleton,hc]
    have hxi : x⁻¹∈({1,x,y}:Finset H) := cover ▸ mem_univ _
    simp only [mem_insert,mem_singleton,inv_eq_one] at hxi
    rcases hxi with h|h|h
    · exact hx h
    · have e' := cube x
      nth_rw 2 [←h] at e'
      exact hx (by simpa using e')
    · rw [←h,mul_inv_cancel,one_mul] at e
      exact hne e
  have rot : b*c*a=1 := by
    have h : b*c=a⁻¹ := eq_inv_of_mul_eq_one_right (by rwa [←mul_assoc])
    rw [h,inv_mul_cancel]
  exact ⟨same a b c ha hb hz eq,same b c a hb hz ha rot⟩

private noncomputable def coreSet (A B : Subgroup G) : Finset G :=
  (A.carrier.toFinite.toFinset.erase 1) ∪ (B.carrier.toFinite.toFinset.erase 1)

private theorem in_core {A B : Subgroup G} {x:G} :
    x∈coreSet A B ↔ x≠1 ∧ (x∈A ∨ x∈B) := by
  classical
  simp only [coreSet,mem_union,mem_erase,Set.Finite.mem_toFinset]
  tauto

private theorem core_card (A B : Subgroup G) (ha : Nat.card A=3) (hb : Nat.card B=3)
    (dis : ∀ x∈A,x∈B → x=1) : (coreSet A B).card=4 := by
  classical
  have sz (H:Subgroup G) (hh : Nat.card H=3) : (H.carrier.toFinite.toFinset.erase 1).card=2 := by
    rw [card_erase_of_mem (by simp)]
    have h : H.carrier.toFinite.toFinset.card=3 := by
      rw [←Set.ncard_eq_toFinset_card H.carrier H.carrier.toFinite,Set.ncard_def]
      exact hh
    omega
  rw [coreSet,card_union_of_disjoint,sz A ha,sz B hb]
  apply Finset.disjoint_left.mpr
  intro x hx hy
  obtain ⟨n,xa⟩ := mem_erase.mp hx
  obtain ⟨_,xb⟩ := mem_erase.mp hy
  exact n (dis _ (by simpa using xa) (by simpa using xb))

private theorem core_inv {A B : Subgroup G} {x:G} (h:x∈coreSet A B) : x⁻¹∈coreSet A B := by
  obtain ⟨hne,h⟩ := in_core.mp h
  exact in_core.mpr ⟨by simpa using hne,h.imp A.inv_mem B.inv_mem⟩

private theorem core_const (A B : Subgroup G) (na : Nat.card A=3) (nb : Nat.card B=3)
    {a b c : G} (ha : a∈coreSet A B) (hb : b∈coreSet A B) (hc : c∈coreSet A B)
    (eq : a*b*c=1) : a=b ∧ b=c := by
  classical
  obtain ⟨an,ha⟩ := in_core.mp ha
  obtain ⟨bn,hb⟩ := in_core.mp hb
  obtain ⟨cn,hc⟩ := in_core.mp hc
  have ab (H:Subgroup G) (a':a∈H) (b':b∈H) : c∈H := by
    have h := eq_inv_of_mul_eq_one_left eq
    rw [←inv_inv c,←h]; exact H.inv_mem (H.mul_mem a' b')
  have bc (H:Subgroup G) (b':b∈H) (c':c∈H) : a∈H := by
    have h := eq_inv_of_mul_eq_one_right (by rwa [mul_assoc] at eq : a*(b*c)=1)
    rw [←inv_inv a,←h]; exact H.inv_mem (H.mul_mem b' c')
  have ac (H:Subgroup G) (a':a∈H) (c':c∈H) : b∈H := by
    have h : a*b=c⁻¹ := eq_inv_of_mul_eq_one_left eq
    have h' : b=a⁻¹*c⁻¹ := by rw [←h,inv_mul_cancel_left]
    rw [h']; exact H.mul_mem (H.inv_mem a') (H.inv_mem c')
  have done (H:Subgroup G) (hn:Nat.card H=3) (a':a∈H) (b':b∈H) (c':c∈H) : a=b ∧ b=c := by
    let x : H := ⟨a,a'⟩
    let y : H := ⟨b,b'⟩
    let z : H := ⟨c,c'⟩
    obtain ⟨xy,yz⟩ := const_triple_of_three (by rwa [←Nat.card_eq_fintype_card]) x y z
      (fun h => an (congrArg Subtype.val h)) (fun h => bn (congrArg Subtype.val h))
      (fun h => cn (congrArg Subtype.val h)) (Subtype.ext eq)
    exact ⟨congrArg Subtype.val xy,congrArg Subtype.val yz⟩
  rcases ha with h|h <;> rcases hb with i|i <;> rcases hc with j|j
  all_goals first | exact done A na h i j | exact done B nb h i j |
    exact done A na h i (ab A h i) | exact done B nb h i (ab B h i) |
    exact done A na h (ac A h j) j | exact done B nb h (ac B h j) j |
    exact done A na (bc A i j) i j | exact done B nb (bc B i j) i j

private theorem core_cube (A B : Subgroup G) (na : Nat.card A=3) (nb : Nat.card B=3)
    {a:G} (ha:a∈coreSet A B) : a*a*a=1 := by
  have cube (H:Subgroup G) (hn:Nat.card H=3) (h:a∈H) : a*a*a=1 := by
    have e : (⟨a,h⟩:H)^Nat.card H=1 := pow_card_eq_one'
    simpa [hn,pow_succ] using congrArg Subtype.val e
  exact (in_core.mp ha).2.elim (cube A na) (cube B nb)

private abbrev Bit := Multiplicative (ZMod 2)
private def spike : Bit := Multiplicative.ofAdd 1
private theorem spike_ne : spike≠1 := by decide +kernel
private theorem spike_sq : spike*spike=1 := by decide +kernel
private theorem spike_inv : spike⁻¹=spike := by decide +kernel

private def doubled (S:Finset G) : Finset (G×Bit) :=
  insert (1,spike) (S.image (fun x => (x,1)))

omit [Fintype G] in
private theorem in_doubled (S:Finset G) (t:G×Bit) :
    t∈doubled S ↔ t=(1,spike) ∨ ∃ x∈S,t=(x,1) := by
  simp [doubled,eq_comm]

private theorem doubled_triangles (A B : Subgroup G) (ha:Nat.card A=3) (hb:Nat.card B=3)
    (dis : ∀ x∈A,x∈B → x=1) : (cayleyProductTriples (doubled (coreSet A B))).card=4 := by
  classical
  let S := coreSet A B
  let diag (x:G) : (G×Bit)×(G×Bit)×(G×Bit) := ((x,1),(x,1),(x,1))
  have one : ∀ x∈S, x≠1 := fun _ h => (in_core.mp h).1
  have e : cayleyProductTriples (doubled S)=S.image diag := by
    ext t
    obtain ⟨a,b,c⟩ := t
    rw [mem_cayleyProductTriples,mem_image]
    constructor
    · rintro ⟨xa,xb,xc,prod⟩
      have first := congrArg Prod.fst prod
      have second := congrArg Prod.snd prod
      rcases (in_doubled S _).mp xa with rfl|⟨a,ma,rfl⟩ <;>
       rcases (in_doubled S _).mp xb with rfl|⟨b,mb,rfl⟩ <;>
       rcases (in_doubled S _).mp xc with rfl|⟨c,mc,rfl⟩
      all_goals simp only [Prod.fst_mul,Prod.snd_mul,Prod.fst_one,Prod.snd_one,
        one_mul,mul_one,spike_sq] at first second
      all_goals first | exact (spike_ne second).elim |
        exact (one _ ma first).elim | exact (one _ mb first).elim | exact (one _ mc first).elim |
        obtain ⟨rfl,rfl⟩ := core_const A B ha hb ma mb mc first; exact ⟨_,mc,rfl⟩
    · rintro ⟨x,m,h⟩
      have e₁ : (x,1)=a := congrArg Prod.fst h
      have e₂ : (x,1)=b := congrArg (fun t : (G×Bit)×(G×Bit)×(G×Bit) => t.2.1) h
      have e₃ : (x,1)=c := congrArg (fun t : (G×Bit)×(G×Bit)×(G×Bit) => t.2.2) h
      subst a; subst b; subst c
      have hx := (in_doubled S (x,1)).mpr (Or.inr ⟨x,m,rfl⟩)
      exact ⟨hx,hx,hx,Prod.ext (core_cube A B ha hb m) (by simp)⟩
  rw [e,card_image_of_injective _ (fun a b h => congrArg (fun t => t.1.1) h)]
  exact core_card A B ha hb dis

theorem two_threes_cayley (A B : Subgroup G) (ha:Nat.card A=3) (hb:Nat.card B=3)
    (dis : ∀ x∈A,x∈B → x=1) :
    ∃ S:Finset (G×Multiplicative (ZMod 2)), IsTriangleRegular (mulCayley (S:Set (G×Multiplicative (ZMod 2)))) 5 2 := by
  classical
  let T := coreSet A B
  let S := doubled T
  have one : (1:G×Bit)∉S := by
    intro h
    rcases (in_doubled T _).mp h with e|⟨x,m,e⟩
    · exact spike_ne (congrArg Prod.snd e).symm
    · exact (in_core.mp m).1 (congrArg Prod.fst e).symm
  have inv : ∀ x∈S,x⁻¹∈S := by
    intro x m
    rcases (in_doubled T _).mp m with rfl|⟨y,hy,rfl⟩
    · exact (in_doubled T _).mpr (Or.inl (Prod.ext inv_one spike_inv))
    · exact (in_doubled T _).mpr (Or.inr ⟨y⁻¹,core_inv hy,Prod.ext rfl inv_one⟩)
  have hd : S.card=5 := by
    have h : (1,spike)∉T.image (fun x => (x,(1:Bit))) := by simp [Ne.symm spike_ne]
    rw [show S=insert (1,spike) (T.image (fun x => (x,(1:Bit)))) from rfl,card_insert_of_notMem h,
      card_image_of_injective _ (fun a b e => congrArg Prod.fst e),core_card A B ha hb dis]
  let D := mulCayley (S:Set (G×Bit))
  have nbr : D.neighborFinset 1=S := by
    ext x; rw [D.mem_neighborFinset,normalized_mul_cayley_adj one inv,inv_one,one_mul]
  have d : D.degree 1=5 := by rw [←D.card_neighborFinset_eq_degree,nbr,hd]
  have tr : trianglesAt D 1=2 := by
    have h := cayley_product_triple_count S one inv
    rw [doubled_triangles A B ha hb dis] at h
    change 4=2*trianglesAt D 1 at h
    omega
  let E (x:G×Bit) : D ≃g D := {
    toEquiv := Equiv.mulLeft x
    map_rel_iff' := by
      intro a b
      change D.Adj (x*a) (x*b) ↔ D.Adj a b
      rw [normalized_mul_cayley_adj one inv,normalized_mul_cayley_adj one inv]
      simp }
  have origin (x : G×Bit) : E x 1=x := mul_one x
  exact ⟨S,fun x => (origin x ▸ (E x).degree_eq 1).trans d,
    fun x => (origin x ▸ trianglesAt_iso (E x) 1).symm.trans tr⟩

#print axioms two_threes_cayley
end TriangleRegular
