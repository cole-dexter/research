import SpectrumCenters

/-! Intersection and difference of closed neighborhoods.
Co-authors and owners: Cole Dexter and GPT 6.2 Astra. -/

namespace TriangleRegular
open Finset
variable {V : Type*} [DecidableEq V]

/-- For symmetric rows of a common size, the product of intersection and difference
is bounded by the mean ordered nonedge counts of the two rows. For adjacent centers
this is the inequality of Hak, Kozerenko, Lohvynov and Yarosh, Lemma 3.4. -/
theorem twice_overlap_le_missing (rows : V → Finset V) (sym : ∀ x y, y∈rows x ↔ x∈rows y)
    (U W : Finset V) (size : ∀ x∈U∩W, (rows x).card=W.card) :
    2 * (U∩W).card * (U\W).card ≤ missing rows U + missing rows W := by
  let C := U∩W
  let I := U\W
  let J := W\U
  have dCI : Disjoint C I := disjoint_left.mpr fun _ hc hi => (mem_sdiff.mp hi).2 (mem_inter.mp hc).2
  have dCJ : Disjoint C J := disjoint_left.mpr fun _ hc hj => (mem_sdiff.mp hj).2 (mem_inter.mp hc).1
  have dWI : Disjoint W I := disjoint_left.mpr fun _ hw hi => (mem_sdiff.mp hi).2 hw
  have eU : C∪I=U := by ext; simp only [C,I,mem_union,mem_inter,mem_sdiff]; tauto
  have eW : C∪J=W := by ext; simp only [C,J,mem_union,mem_inter,mem_sdiff]; tauto
  have ca := card_union_of_disjoint dWI
  have per (x : V) (hx : x∈C) : I.card≤((W∪I)\rows x).card := by
    have bal := card_sdiff_add_card_inter (W∪I) (rows x)
    have lt := card_le_card (inter_subset_right (s₁:=W∪I) (s₂:=rows x))
    rw [size x hx] at lt
    omega
  have low := sum_le_sum per
  simp only [sum_const,nsmul_eq_mul] at low
  change C.card*I.card≤missBetween rows C (W∪I) at low
  rw [miss_union_right rows sym C dWI,←eW,miss_union_right rows sym C dCJ] at low
  have hu := missing_union rows sym dCI
  have hw := missing_union rows sym dCJ
  rw [eU,miss_symm rows sym I C] at hu
  rw [eW,miss_symm rows sym J C] at hw
  change 2*C.card*I.card≤_
  change C.card*I.card≤missing rows C+_+_ at low
  nlinarith only [low,hu,hw,Nat.zero_le (missing rows I),Nat.zero_le (missing rows J)]

theorem sharp_overlap {rows : V→Finset V} {k η : ℕ} (size : ∀ x, (rows x).card=k+1)
    (sym : ∀ x y, y∈rows x ↔ x∈rows y) (budget : ∀ x, missing rows (rows x)=η)
    (u v : V) : (rows u∩rows v).card*(rows u\rows v).card≤η := by
  have q := twice_overlap_le_missing rows sym (rows u) (rows v) (fun x _ => (size x).trans (size v).symm)
  rw [budget,budget,Nat.mul_assoc] at q
  omega

end TriangleRegular
