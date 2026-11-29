import NearCliqueRows

/-! Exclusion of the second open interval in the local triangle spectrum.
Co-authors and owners: Cole Dexter and GPT 6.2 Astra. -/

namespace TriangleRegular
open Finset
variable {V : Type*} [DecidableEq V]

/-- A k-regular triangle-regular graph with doubled deficit below 2(k−1)
has doubled deficit at most k. This is the local nonexistence estimate of
Hak, Kozerenko, Lohvynov and Yarosh before the second positive endpoint. -/
theorem small_budget_le_degree [Nonempty V] {rows : V→Finset V} {k η : ℕ}
    (size : ∀ x,(rows x).card=k+1) (self : ∀ x,x∈rows x)
    (sym : ∀ x y,y∈rows x ↔ x∈rows y) (budget : ∀ x,missing rows (rows x)=η)
    (upper : η<2*(k-1)) : η≤k := by
  obtain ⟨u⟩ := (inferInstance : Nonempty V)
  have point (v : V) (mem : v∈(rows u).erase u) : (rows u\rows v).card≤1 := by
    obtain ⟨ne,adj⟩ := mem_erase.mp mem
    let c := (rows u∩rows v).card
    let d := (rows u\rows v).card
    have hu : u∈rows u∩rows v := mem_inter.mpr ⟨self u,(sym u v).mp adj⟩
    have hv : v∈rows u∩rows v := mem_inter.mpr ⟨adj,self v⟩
    have cc : 2≤c := by
      by_contra! lt
      exact ne (card_le_one.mp (by omega : (rows u∩rows v).card≤1) v hv u hu)
    have q : d+c=k+1 := (card_sdiff_add_card_inter _ _).trans (size u)
    have prod : c*d≤η := sharp_overlap size sym budget u v
    change d≤1
    by_contra! bad
    obtain ⟨i,hi⟩ := Nat.exists_eq_add_of_le' (show 2≤d by omega)
    obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le' cc
    rw [hi,hj] at q prod
    have below : k-1=i+j+2 := by omega
    rw [below] at upper
    nlinarith only [prod,q,upper,Nat.zero_le (j*i)]
  have h := sum_le_sum point
  rw [sum_const,nsmul_eq_mul,mul_one,card_erase_of_mem (self u),size] at h
  have eq := sum_erase_add (rows u) (fun v => (rows u\rows v).card) (self u)
  change _+_=missing rows (rows u) at eq
  have z : (rows u\rows u).card=0 := by simp
  rw [z,add_zero,budget] at eq
  change (∑ v∈(rows u).erase u,(rows u\rows v).card)≤k at h
  omega

end TriangleRegular
