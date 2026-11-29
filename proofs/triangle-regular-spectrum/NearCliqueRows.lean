import SharpRowOverlap

/-! Exact low-deficit restrictions for symmetric neighborhood rows.
Co-authors and owners: Cole Dexter and GPT 6.2 Astra. -/

namespace TriangleRegular
open Finset
variable {V : Type*} [DecidableEq V]

theorem diff_triangle' (A B C : Finset V) :
    (A\C).card≤(A\B).card+(B\C).card := by
  apply le_trans _ (card_union_le (A\B) (B\C))
  apply card_le_card
  intro x hx
  obtain ⟨ha,hc⟩ := mem_sdiff.mp hx
  by_cases hb : x∈B
  · exact mem_union_right _ (mem_sdiff.mpr ⟨hb,hc⟩)
  · exact mem_union_left _ (mem_sdiff.mpr ⟨ha,hb⟩)

theorem small_diff {rows : V→Finset V} {k η : ℕ}
    (size : ∀ x, (rows x).card=k+1) (sym : ∀ x y, y∈rows x ↔ x∈rows y)
    (budget : ∀ x, missing rows (rows x)=η) (limit : η≤k)
    {u v : V} (over : 2≤(rows u∩rows v).card) :
    (rows u\rows v).card≤1 := by
  let c := (rows u∩rows v).card
  let d := (rows u\rows v).card
  have key : c*d≤η := sharp_overlap size sym budget u v
  have q : d+c=k+1 := (card_sdiff_add_card_inter _ _).trans (size u)
  change d≤1
  by_contra! bad
  have dc : 2≤d := by omega
  have cc : 2≤c := over
  have lb := Nat.mul_le_mul_right c dc
  have lb' := Nat.mul_le_mul_left d cc
  obtain ⟨i,hi⟩ := Nat.exists_eq_add_of_le' dc
  obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le' cc
  rw [hi,hj] at key q
  nlinarith only [key,q,limit,Nat.zero_le (i*j)]

private theorem adjacent_overlap {rows : V→Finset V} (self : ∀ x,x∈rows x)
    (sym : ∀ x y,y∈rows x ↔ x∈rows y) {u v : V} (adj : v∈rows u) (ne : v≠u) :
    2≤(rows u∩rows v).card := by
  have hu := mem_inter.mpr ⟨self u,(sym u v).mp adj⟩
  have hv := mem_inter.mpr ⟨adj,self v⟩
  by_contra! lt
  exact ne (card_le_one.mp (by omega : (rows u∩rows v).card≤1) v hv u hu)

/-- If a symmetric family of closed neighborhoods of degree k has positive
constant doubled deficit at most k, that deficit equals k, and each distinct
pair of neighbors has row difference one. -/
theorem first_gap_rows [Nonempty V] {rows : V→Finset V} {k η : ℕ}
    (size : ∀ x, (rows x).card=k+1) (self : ∀ x,x∈rows x)
    (sym : ∀ x y,y∈rows x ↔ x∈rows y) (budget : ∀ x,missing rows (rows x)=η)
    (pos : 0<η) (limit : η≤k) :
    η=k ∧ ∀ u v, v∈rows u → v≠u → (rows u\rows v).card=1 := by
  have le_one (u v : V) (a : v∈rows u) : (rows u\rows v).card≤1 := by
    by_cases eq : v=u
    · subst v; simp
    · exact small_diff size sym budget limit (adjacent_overlap self sym a eq)
  obtain ⟨u⟩ := (inferInstance : Nonempty V)
  have eq : η=k := by
    by_contra ne
    have vanishes (v : V) (mem : v∈rows u) : (rows u\rows v).card=0 := by
      have b := le_one u v mem
      by_contra nz
      have one : (rows u\rows v).card=1 := by omega
      have pair := sharp_overlap size sym budget u v
      have parts := card_sdiff_add_card_inter (rows u) (rows v)
      rw [one,mul_one] at pair
      rw [one,size] at parts
      omega
    have sum := sum_congr rfl vanishes
    change missing rows (rows u)=∑ _x∈rows u,0 at sum
    simp [budget] at sum
    omega
  refine ⟨eq,?_⟩
  intro x v hv ne
  let U := (rows x).erase x
  have cs : U.card=k := by simp [U,card_erase_of_mem (self x),size]
  have sums : (∑ u∈U,(rows x\rows u).card)=∑ _u∈U,1 := by
    have full := sum_erase_add (rows x) (fun u => (rows x\rows u).card) (self x)
    change _+_=missing rows (rows x) at full
    simp only [sdiff_self,budget] at full
    rw [sum_const,nsmul_eq_mul,mul_one,cs,←eq]
    exact full
  apply (sum_eq_sum_iff_of_le (fun u hu => le_one x u (mem_erase.mp hu).2)).mp sums
  exact mem_erase.mpr ⟨ne,hv⟩

/-- Ordered nonedges in any finite induced set occur in reversed pairs. -/
theorem even_missing (rows : V→Finset V) (self : ∀ x,x∈rows x)
    (sym : ∀ x y,y∈rows x ↔ x∈rows y) (U : Finset V) : Even (missing rows U) := by
  induction U using Finset.induction_on with
  | empty => simp [missing,missBetween]
  | @insert u S hu ih =>
    have dis : Disjoint S {u} := by simpa [disjoint_singleton_right] using hu
    have e := missing_union rows sym dis
    rw [union_singleton] at e
    have z : missing rows {u}=0 := by simp [missing,missBetween,self]
    rw [z,add_zero] at e
    rw [e]
    exact Even.add ih (even_two_mul _)

end TriangleRegular
