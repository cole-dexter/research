import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.BigOperators.Ring.Finset

-- Co-authors and owners: Cole Dexter and GPT 6.2 Astra.
namespace LozengeMatching
open Finset
variable {A B R : Type*} [DecidableEq A] [DecidableEq B]

/-- A set of bipartite edges is a matching when each endpoint projection is injective. -/
def IsMatching (S : Finset (A × B)) : Prop :=
  Set.InjOn Prod.fst (S : Set (A×B)) ∧ Set.InjOn Prod.snd (S : Set (A×B))

noncomputable def matchings (E : Finset (A×B)) : Finset (Finset (A×B)) := by
  classical exact E.powerset.filter IsMatching

omit [DecidableEq A] [DecidableEq B] in
@[simp] theorem mem_matchings {E S : Finset (A×B)} :
    S ∈ matchings E ↔ S ⊆ E ∧ IsMatching S := by classical simp [matchings]

noncomputable def partition [CommSemiring R] (E : Finset (A×B)) (x : R) : R :=
  ∑ S ∈ matchings E, x^S.card

def removeLeft (E : Finset (A×B)) (a : A) := E.filter fun e => e.1 ≠ a
def removeEnds (E : Finset (A×B)) (a : A) (b : B) :=
  E.filter fun e => e.1 ≠ a ∧ e.2 ≠ b

omit [DecidableEq B] in
theorem left_filter (E : Finset (A×B)) (a : A) :
    matchings (removeLeft E a) = (matchings E).filter (fun S => a ∉ S.image Prod.fst) := by
  classical
  ext S
  simp only [mem_matchings,mem_filter,removeLeft,Finset.subset_iff,mem_image]
  constructor
  · rintro ⟨h,hS⟩
    refine ⟨⟨fun e he => (h he).1,hS⟩,?_⟩
    rintro ⟨e,he,eq⟩
    exact (h he).2 eq
  · rintro ⟨⟨h,hS⟩,ha⟩
    exact ⟨fun e he => ⟨h he,fun eq => ha ⟨e,he,eq⟩⟩,hS⟩

omit [DecidableEq B] in
/-- Summing the partition polynomial over left-vertex deletions marks an unoccupied left vertex. -/
theorem sum_left_deletions [CommSemiring R] (D : Finset A) (E : Finset (A×B))
    (hD : ∀ e ∈ E, e.1 ∈ D) (x : R) :
    ∑ a ∈ D, partition (removeLeft E a) x =
      ∑ S ∈ matchings E, ((D.card-S.card : ℕ):R) * x^S.card := by
  classical
  simp only [partition,left_filter,sum_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro S hS
  have sub : S.image Prod.fst ⊆ D := by
    intro a ha
    obtain ⟨e,he,rfl⟩ := mem_image.mp ha
    exact hD e ((mem_matchings.mp hS).1 he)
  have cc : (S.image Prod.fst).card = S.card :=
    card_image_of_injOn (mem_matchings.mp hS).2.1
  rw [← sum_filter]
  have hf : D.filter (fun a => a ∉ S.image Prod.fst) = D \ S.image Prod.fst := by
    ext a
    simp
  rw [hf,sum_const,card_sdiff_of_subset sub,cc,nsmul_eq_mul]


private theorem remove_edge {S E : Finset (A×B)} {e : A×B}
    (hM : S ∈ matchings E) (he : e ∈ S) :
    S.erase e ∈ matchings (removeEnds E e.1 e.2) := by
  rw [mem_matchings] at hM ⊢
  constructor
  · intro f hf
    have h := mem_erase.mp hf
    exact mem_filter.mpr ⟨hM.1 h.2, fun eq => h.1 (hM.2.1 h.2 he eq),
      fun eq => h.1 (hM.2.2 h.2 he eq)⟩
  · exact ⟨hM.2.1.mono (erase_subset _ _),hM.2.2.mono (erase_subset _ _)⟩

private theorem add_edge {S E : Finset (A×B)} {e : A×B}
    (hM : S ∈ matchings (removeEnds E e.1 e.2)) (he : e ∈ E) :
    insert e S ∈ matchings E := by
  rw [mem_matchings] at hM ⊢
  have fresh (f) (hf : f∈S) : f.1 ≠ e.1 ∧ f.2 ≠ e.2 := (mem_filter.mp (hM.1 hf)).2
  refine ⟨Finset.insert_subset he (fun f hf => (mem_filter.mp (hM.1 hf)).1),?_,?_⟩
  · intro f hf g hg hfg
    by_cases fe : f=e
    · subst f
      by_contra eg
      exact (fresh g (mem_of_mem_insert_of_ne hg (Ne.symm eg))).1 hfg.symm
    · have fS : f∈S := mem_of_mem_insert_of_ne hf fe
      by_cases ge : g=e
      · subst g
        exact False.elim ((fresh f fS).1 hfg)
      · exact hM.2.1 fS (mem_of_mem_insert_of_ne hg ge) hfg
  · intro f hf g hg hfg
    by_cases fe : f=e
    · subst f
      by_contra eg
      exact (fresh g (mem_of_mem_insert_of_ne hg (Ne.symm eg))).2 hfg.symm
    · have fS : f∈S := mem_of_mem_insert_of_ne hf fe
      by_cases ge : g=e
      · subst g
        exact False.elim ((fresh f fS).2 hfg)
      · exact hM.2.2 fS (mem_of_mem_insert_of_ne hg ge) hfg

private theorem partition_at_edge [CommSemiring R] (E : Finset (A×B)) (e : A×B)
    (he : e∈E) (x : R) :
    (∑ S ∈ (matchings E).filter (fun S => e∈S), x^S.card) =
      x*partition (removeEnds E e.1 e.2) x := by
  classical
  unfold partition
  rw [mul_sum]
  symm
  refine sum_bij' (fun S _ => insert e S) (fun S _ => S.erase e) ?_ ?_ ?_ ?_ ?_
  · intro S hS
    exact mem_filter.mpr ⟨add_edge hS he,mem_insert_self _ _⟩
  · intro S hS
    exact remove_edge (mem_filter.mp hS).1 (mem_filter.mp hS).2
  · intro S hS
    have fr : e ∉ S := fun hm => (mem_filter.mp ((mem_matchings.mp hS).1 hm)).2.1 rfl
    exact erase_insert fr
  · intro S hS
    exact insert_erase (mem_filter.mp hS).2
  · intro S hS
    have fr : e ∉ S := fun hm => (mem_filter.mp ((mem_matchings.mp hS).1 hm)).2.1 rfl
    rw [card_insert_of_notMem fr,pow_succ,mul_comm]

/-- Split by the unique occupied edge with a prescribed endpoint. -/
private theorem partition_side {C : Type*} [DecidableEq C] [CommSemiring R]
    (E : Finset (A×B)) (endpoint : A×B → C) (a : C) (x : R)
    (unique : ∀ S ∈ matchings E, Set.InjOn endpoint (S : Set (A×B))) :
    partition E x = partition (E.filter (fun e => endpoint e ≠ a)) x +
      ∑ e ∈ E.filter (fun e => endpoint e=a), x*partition (removeEnds E e.1 e.2) x := by
  classical
  let row := E.filter (fun e => endpoint e=a)
  have part : (∑ e ∈ row, x*partition (removeEnds E e.1 e.2) x) =
      ∑ e ∈ row, ∑ S ∈ matchings E, if e∈S then x^S.card else 0 := by
    apply sum_congr rfl
    intro e he
    rw [←partition_at_edge E e (mem_filter.mp he).1 x, sum_filter]
  change partition E x = partition (E.filter (fun e => endpoint e ≠ a)) x + ∑ e ∈ row, _
  have drop : matchings (E.filter (fun e => endpoint e ≠ a)) =
      (matchings E).filter (fun S => a ∉ S.image endpoint) := by
    ext S
    simp only [mem_matchings,mem_filter,Finset.subset_iff,mem_image]
    constructor
    · rintro ⟨h,hS⟩
      exact ⟨⟨fun e he => (h he).1,hS⟩,fun ⟨e,he,ea⟩ => (h he).2 ea⟩
    · rintro ⟨⟨h,hS⟩,ha⟩
      exact ⟨fun e he => ⟨h he,fun ea => ha ⟨e,he,ea⟩⟩,hS⟩
  rw [part, sum_comm (s:=row), partition, partition, drop, sum_filter, ←sum_add_distrib]
  apply sum_congr rfl
  intro S hS
  by_cases ha : a∈S.image endpoint
  · obtain ⟨e,he,ea⟩ := mem_image.mp ha
    have hrow : e ∈ row := mem_filter.mpr ⟨(mem_matchings.mp hS).1 he,ea⟩
    rw [if_neg (not_not.mpr ha),zero_add,sum_eq_single e]
    · simp [he]
    · intro f hf hfe
      have absent : f∉S := fun fs =>
        hfe (unique S hS fs he ((mem_filter.mp hf).2.trans ea.symm))
      simp [absent]
    · exact fun h => (h hrow).elim
  · rw [if_pos ha]
    have z : (∑ e ∈ row, if e ∈ S then x^S.card else 0) = 0 := by
      apply sum_eq_zero
      intro e he
      have absent : e∉S := fun es => ha (mem_image.mpr ⟨e,es,(mem_filter.mp he).2⟩)
      simp [absent]
    rw [z,add_zero]


theorem partition_delete [CommSemiring R] (E : Finset (A×B)) (a : A) (x : R) :
    partition E x = partition (removeLeft E a) x +
      ∑ e ∈ E.filter (fun e => e.1=a), x*partition (removeEnds E e.1 e.2) x :=
  partition_side E Prod.fst a x (fun _ h => (mem_matchings.mp h).2.1)

def removeRight (E : Finset (A×B)) (b : B) := E.filter fun e => e.2 ≠ b

theorem partition_delete_right [CommSemiring R] (E : Finset (A×B)) (b : B) (x : R) :
    partition E x = partition (removeRight E b) x +
      ∑ e ∈ E.filter (fun e => e.2=b), x*partition (removeEnds E e.1 e.2) x :=
  partition_side E Prod.snd b x (fun _ h => (mem_matchings.mp h).2.2)

end LozengeMatching
