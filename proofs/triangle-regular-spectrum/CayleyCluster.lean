import SpectrumCenters
import Mathlib.Combinatorics.SimpleGraph.Cayley
import Mathlib.Algebra.Group.Subgroup.Basic

/-! The high-overlap class at zero in a Cayley graph is a subgroup. -/
namespace TriangleRegular
open Finset SimpleGraph
variable {A : Type*} [AddGroup A] [Fintype A] [DecidableEq A]

private theorem translate_closed (S : Set A) [DecidablePred (·∈S)] (d u v : A) :
    d+v∈closedRow (addCayley S) (d+u) ↔ v∈closedRow (addCayley S) u := by
  simp only [mem_closedRow,add_left_cancel_iff,addCayley_adj_add_iff_right]

theorem cayley_close_translate (S : Set A) [DecidablePred (·∈S)] (s : ℕ) (d x y : A) :
    Close (closedRow (addCayley S)) s (d+x) (d+y) ↔ Close (closedRow (addCayley S)) s x y := by
  let rows := closedRow (addCayley S)
  have card : (rows x ∩ rows y).card = (rows (d+x) ∩ rows (d+y)).card := by
    refine card_bij' (fun v _ => d+v) (fun w _ => -d+w) ?_ ?_ ?_ ?_
    · intro v hv
      exact mem_inter.mpr ⟨(translate_closed S d x v).2 (mem_inter.mp hv).1,
        (translate_closed S d y v).2 (mem_inter.mp hv).2⟩
    · intro w hw
      have tx := (translate_closed S d x (-d+w)).1
      have ty := (translate_closed S d y (-d+w)).1
      simp only [add_neg_cancel_left] at tx ty
      exact mem_inter.mpr ⟨tx (mem_inter.mp hw).1,ty (mem_inter.mp hw).2⟩
    · intro v _; simp
    · intro v _; simp
  change _ < 2*(rows (d+x) ∩ rows (d+y)).card ↔ _ < 2*(rows x∩rows y).card
  rw [card]

def zeroClusterSubgroup (S : Set A) [DecidablePred (·∈S)] (s : ℕ)
    (eq : Equivalence (Close (closedRow (addCayley S)) s)) : AddSubgroup A where
  carrier := ↑(cluster (closedRow (addCayley S)) s 0)
  zero_mem' := mem_cluster.mpr (eq.refl _)
  add_mem' {a b} ha hb := by
    apply mem_cluster.mpr
    apply eq.trans (mem_cluster.mp ha)
    simpa using (cayley_close_translate S s a 0 b).2 (mem_cluster.mp hb)
  neg_mem' {a} ha := by
    apply mem_cluster.mpr
    apply eq.symm
    simpa using (cayley_close_translate S s (-a) 0 a).2 (mem_cluster.mp ha)

/-- Generators for the complementary Cayley graph on a subgroup. -/
noncomputable def complementaryGenerators (S : Set A) (H : AddSubgroup A) : Finset H := by
  classical exact univ.filter (fun h : H => h ≠ 0 ∧ ¬(addCayley S).Adj (0:A) h)

theorem complementary_generators_zero (S : Set A) (H : AddSubgroup A) :
    0 ∉ complementaryGenerators S H := by
  classical simp [complementaryGenerators]

theorem complementary_generators_neg (S : Set A) (H : AddSubgroup A) {h : H}
    (hh : h ∈ complementaryGenerators S H) : -h ∈ complementaryGenerators S H := by
  classical
  simp only [complementaryGenerators,mem_filter,mem_univ,true_and] at hh ⊢
  refine ⟨neg_ne_zero.mpr hh.1,?_⟩
  intro e
  have t := (addCayley_adj_add_iff_right (s:=S) (d:=(h:A)) (u:=0) (v:=(-(h:A)))).mpr e
  apply hh.2
  simpa using t.symm

theorem subgroup_complement_is_cayley (S : Set A) (H : AddSubgroup A) :
    ((addCayley S).induce (H : Set A))ᶜ = addCayley (complementaryGenerators S H : Set H) := by
  classical
  ext x y
  have translated (u v : H) :
      (addCayley S).Adj 0 (((-u+v : H) : A)) ↔ (addCayley S).Adj u.val v.val := by
    have h := addCayley_adj_add_iff_right (s:=S) (d:=(u:A)) (u:=0) (v:=(-(u:A)+(v:A)))
    simpa using h.symm
  rw [compl_adj,addCayley_adj]
  change (x ≠ y ∧ ¬(addCayley S).Adj x.val y.val) ↔
    x ≠ y ∧ (-x+y∈complementaryGenerators S H ∨ -y+x∈complementaryGenerators S H)
  simp only [complementaryGenerators,mem_filter,mem_univ,true_and,
    translated]
  constructor
  · rintro ⟨ne,ad⟩
    refine ⟨ne,Or.inl ⟨?_,ad⟩⟩
    intro zero
    apply ne
    exact neg_add_eq_zero.mp zero
  · rintro ⟨ne,h⟩
    exact ⟨ne,h.elim (fun p => p.2) (fun p ad => p.2 ad.symm)⟩
end TriangleRegular
