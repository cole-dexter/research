import Mathlib

-- Cole Dexter (@cole-dexter) and GPT-6 via Codex

/-!
# Removing large subfamilies with small parity support

For rows indexed by `ι` and coordinates indexed by `α`, let `f S` be the support of the
sum of the rows in `S` over the field of two elements. Full row rank means that `f` is
injective. Only injectivity is needed here, so the counting result also applies to other
injective encodings by subsets of the coordinates.
-/

namespace DistanceOrders

open Finset

variable {ι α : Type*} [Fintype ι] [Fintype α]

/-- An injective support map bounds the number of subfamilies of small support. -/
theorem small_support_count (f : Finset ι → Finset α) (hf : Function.Injective f) (q : ℕ) :
    (univ.filter (fun S : Finset ι => (f S).card ≤ q)).card ≤
      ∑ j ∈ range (q + 1), (Fintype.card α).choose j := by
  classical
  let B := univ.filter (fun S : Finset ι => (f S).card ≤ q)
  let layers := fun j => powersetCard j (univ : Finset α)
  have hsub : B.image f ⊆ (range (q + 1)).biUnion layers := by
    intro V hV
    obtain ⟨S, hS, rfl⟩ := mem_image.mp hV
    exact mem_biUnion.mpr ⟨(f S).card, mem_range.mpr
      (Nat.lt_succ_of_le (mem_filter.mp hS).2),
      mem_powersetCard.mpr ⟨subset_univ _, rfl⟩⟩
  calc
    B.card = (B.image f).card := (card_image_of_injective B hf).symm
    _ ≤ ((range (q + 1)).biUnion layers).card := card_le_card hsub
    _ ≤ ∑ j ∈ range (q + 1), (layers j).card := card_biUnion_le
    _ = _ := by simp only [layers, card_powersetCard, card_univ]

/-- Count ordered samples with replacement that miss some member of a family.
Passing to the image of a successful sample forgets repetitions. -/
theorem exists_hitting_set (B : Finset (Finset ι)) (L t : ℕ)
    (hlarge : ∀ S ∈ B, L ≤ S.card)
    (hcount : B.card * (Fintype.card ι - L) ^ t < (Fintype.card ι) ^ t) :
    ∃ D : Finset ι, D.card ≤ t ∧ ∀ S ∈ B, ∃ i ∈ D, i ∈ S := by
  classical
  let miss (S : Finset ι) : Finset (Fin t → ι) :=
    Fintype.piFinset (fun _ : Fin t => Sᶜ)
  have hmiss (S : Finset ι) (hS : S ∈ B) :
      (miss S).card ≤ (Fintype.card ι - L) ^ t := by
    simpa [miss, Fintype.card_piFinset, Finset.card_compl] using
      Nat.pow_le_pow_left (Nat.sub_le_sub_left (hlarge S hS) (Fintype.card ι)) t
  have hlt : (B.biUnion miss).card < (univ : Finset (Fin t → ι)).card := by
    calc
      _ ≤ ∑ S ∈ B, (miss S).card := card_biUnion_le
      _ ≤ ∑ _S ∈ B, (Fintype.card ι - L) ^ t := sum_le_sum hmiss
      _ = B.card * (Fintype.card ι - L) ^ t := sum_const_nat (fun _ _ => rfl)
      _ < (Fintype.card ι) ^ t := hcount
      _ = _ := by simp
  obtain ⟨sample, _, hsample⟩ := exists_mem_notMem_of_card_lt_card hlt
  refine ⟨univ.image sample, card_image_le.trans (by simp), ?_⟩
  intro S hS
  by_contra! h
  apply hsample
  refine mem_biUnion.mpr ⟨S, hS, Fintype.mem_piFinset.mpr ?_⟩
  intro j
  exact mem_compl.mpr (h (sample j) (mem_image.mpr ⟨j, mem_univ _, rfl⟩))

/-- Deleting at most `t` rows can hit every subfamily of size at least `L` whose
support has size at most `q`, provided the displayed counting inequality holds. -/
theorem delete_large_small_support (f : Finset ι → Finset α) (hf : Function.Injective f)
    (q L t : ℕ)
    (hcount : (∑ j ∈ range (q + 1), (Fintype.card α).choose j) *
      (Fintype.card ι - L) ^ t < (Fintype.card ι) ^ t) :
    ∃ D : Finset ι, D.card ≤ t ∧ ∀ S : Finset ι, L ≤ S.card → (f S).card ≤ q →
      ∃ i ∈ D, i ∈ S := by
  let B := univ.filter (fun S : Finset ι => (f S).card ≤ q)
  let A := B.filter (fun S => L ≤ S.card)
  have hA : A.card ≤ ∑ j ∈ range (q + 1), (Fintype.card α).choose j :=
    (card_filter_le B _).trans (small_support_count f hf q)
  obtain ⟨D, hD, hit⟩ := exists_hitting_set A L t
    (fun _ hS => (mem_filter.mp hS).2)
    (lt_of_le_of_lt (Nat.mul_le_mul_right _ hA) hcount)
  refine ⟨D, hD, fun S hL hq => hit S ?_⟩
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, hq⟩, hL⟩

end DistanceOrders
