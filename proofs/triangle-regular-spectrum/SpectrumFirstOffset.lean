import SpectrumShell
import SpectrumInducedComplement
import NearCliquePartition
import FirstOffsetConstructions

/-! The first attainable offset in a separated band.
Co-authors and owners: Cole Dexter and GPT 6.2 Astra. -/

namespace TriangleRegular
open Finset SimpleGraph

/-- In every sufficiently separated band, the first positive correction is exactly
the band index, and it is permitted precisely by two explicit divisibility tests. -/
theorem first_offset_necessary {V : Type*} [Fintype V] [Nonempty V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {r c k η : ℕ}
    (reg : IsTriangleRegular G r c) (hk : 2≤k) (large : 128*(k+1)^2<r)
    (offset : 2*(r.choose 2-c)+η=r*k) (positive : 0<η) (within : η≤k) :
    η=k ∧ (k-1∣r-1 ∨ Even k ∧ k+2∣r-1) := by
  let rows := closedRow G
  have sz (v : V) : (rows v).card=r+1 := regular_card G reg v
  have self (v : V) : v∈rows v := mem_insert_self _ _
  obtain ⟨eq,shape⟩ := first_shell_rows sz self (fun a b => closedRow_symm G b a)
    (regular_rowLoss G reg) offset within large
  obtain ⟨u⟩ := (inferInstance : Nonempty V)
  let H := cluster rows (r+1) u
  have hu : u∈H := mem_cluster.mpr (eq.refl u)
  let f := (H\rows u).card
  let a := (rows u\H).card
  obtain ⟨card,holes,cases⟩ := shape u
  change H.card+a=r+1+f at card
  change ∀ v∈H,(H\rows v).card=f at holes
  rcases cases with ⟨az,fk⟩|⟨ao,fk,et,_⟩
  · change a=0 at az
    change f=k at fk
    have ins (v : V) (h : v∈H) : rows v⊆H := by
      have b := class_balance H (rows v)
      rw [sz,holes v h] at b
      apply sdiff_eq_empty_iff_subset.mp
      apply card_eq_zero.mp
      omega
    have omitted (v : V) (h : v∈H) : (H\closedRow G v).card=k := (holes v h).trans fk
    let J := (G.induce (H : Set V))ᶜ
    let : Nonempty (H : Set V) := ⟨⟨u,hu⟩⟩
    obtain ⟨deg,joffset⟩ := induced_complement_deficit G H reg ins omitted
    have jsize (v : (H : Set V)) : (closedRow J v).card=k+1 := (card_closedRow J v).trans (congrArg (·+1) (deg v))
    have jself (v : (H : Set V)) : v∈closedRow J v := mem_insert_self _ _
    have jsym (x y : (H : Set V)) := closedRow_symm J y x
    have budget (v : (H : Set V)) : missing (closedRow J) (closedRow J v)=η := by
      have j := joffset v
      have cc : missing (closedRow J) (closedRow J v)=2*(k.choose 2-trianglesAt J v) :=
        closedRow_missing J k deg v
      change 2*(r.choose 2-c)+2*(k.choose 2-trianglesAt J v)=r*k at j
      omega
    have et := (first_gap_rows jsize jself jsym budget positive within).1
    refine ⟨et,?_⟩
    by_cases two : k=2
    · left; simp [two]
    · obtain ⟨even,div⟩ := first_positive_component_divides (by omega : 3≤k)
        jsize jself jsym (fun v => (budget v).trans et)
      have bCard : Fintype.card (H : Set V)=H.card := Fintype.card_coe _
      rw [bCard] at div
      refine Or.inr ⟨even,?_⟩
      have hr : 1≤r := by nlinarith
      rwa [show H.card=(k+2)+(r-1) by omega,Nat.dvd_add_right (Nat.dvd_refl _)] at div
  · change a=1 at ao
    change f+2=k at fk
    have all (v : V) (hv : v∈H) : (H\closedRow G v).card=f ∧
        ∀ x∈H\closedRow G v, ∀ y∈H\closedRow G v, x≠y → y∉closedRow G x := by
      have next := shape v
      have he : cluster rows (r+1) v=H := cluster_eq_of_mem eq hv
      dsimp only at next
      rw [he] at next
      rcases next.2.2 with ⟨_,bad⟩|⟨_,_,_,good⟩
      · have h := holes v hv
        omega
      · exact ⟨holes v hv,good⟩
    obtain ⟨m,order,_⟩ := equipartite_block G H f all
    have div : f+1∣H.card := ⟨m,by simpa only [mul_comm] using order⟩
    have hr : 1≤r := by nlinarith
    rw [show H.card=(f+1)+(r-1) by omega,Nat.dvd_add_right (Nat.dvd_refl _)] at div
    exact ⟨et,Or.inl (by simpa only [show k-1=f+1 by omega] using div)⟩

theorem first_offset_iff (r k c η : ℕ) (hk : 2≤k) (large : 128*(k+1)^2<r)
    (offset : 2*(r.choose 2-c)+η=r*k) (positive : 0<η) (within : η≤k) :
    FirstOffset.Realized r c ↔ η=k ∧ (k-1∣r-1 ∨ Even k ∧ k+2∣r-1) := by
  classical
  constructor
  · rintro ⟨n,G,reg⟩
    exact first_offset_necessary G reg hk large offset positive within
  · rintro ⟨rfl,h⟩
    exact FirstOffset.first_offset_construct r η c (by nlinarith) hk offset h

#print axioms first_offset_iff
end TriangleRegular
