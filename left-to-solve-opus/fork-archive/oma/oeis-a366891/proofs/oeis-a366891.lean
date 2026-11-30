import OMAStatements.S_oeis_a366891

/-! Proof: an RGS transform depends only on which indices carry equal values, and an RGS transform has exactly the same equalities as the sequence it transforms; A351040 is the RGS transform of the same triplet, composed with A163511 (positive values). -/

namespace A366891Proof
open OMA.S_oeis_a366891

open Classical in
theorem firstIdx_spec {α : Type*} (f : ℕ → α) (n : ℕ) : f (firstIdx f n) = f n := by
  unfold firstIdx
  exact Nat.find_spec (⟨n, rfl⟩ : ∃ k, f k = f n)

open Classical in
theorem firstIdx_min {α : Type*} (f : ℕ → α) (n k : ℕ) (hk : f k = f n) : firstIdx f n ≤ k := by
  unfold firstIdx
  exact Nat.find_min' _ hk

theorem firstIdx_congr {α β : Type*} (f : ℕ → α) (g : ℕ → β) (n m : ℕ)
    (h : ∀ k, f k = f n ↔ g k = g m) : firstIdx f n = firstIdx g m := by
  apply le_antisymm
  · exact firstIdx_min f n _ ((h _).2 (firstIdx_spec g m))
  · exact firstIdx_min g m _ ((h _).1 (firstIdx_spec f n))

open Classical in
theorem card_image_congr {α β : Type*} (f : ℕ → α) (g : ℕ → β)
    (h : ∀ i j, f i = f j ↔ g i = g j) (m : ℕ) :
    ((Finset.range m).image f).card = ((Finset.range m).image g).card := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.range_add_one, Finset.image_insert, Finset.image_insert]
    have hiff : f m ∈ (Finset.range m).image f ↔ g m ∈ (Finset.range m).image g := by
      simp only [Finset.mem_image, Finset.mem_range]
      constructor
      · rintro ⟨k, hk, e⟩; exact ⟨k, hk, (h k m).1 e⟩
      · rintro ⟨k, hk, e⟩; exact ⟨k, hk, (h k m).2 e⟩
    by_cases hf : f m ∈ (Finset.range m).image f
    · rw [Finset.card_insert_of_mem hf, Finset.card_insert_of_mem (hiff.1 hf), ih]
    · rw [Finset.card_insert_of_notMem hf, Finset.card_insert_of_notMem (fun hg => hf (hiff.2 hg)), ih]

theorem rgs_congr {α β : Type*} (f : ℕ → α) (g : ℕ → β)
    (h : ∀ i j, f i = f j ↔ g i = g j) (n : ℕ) : rgs f n = rgs g n := by
  unfold rgs
  rw [firstIdx_congr f g n n (fun k => h k n)]
  exact card_image_congr f g h _

open Classical in
theorem rgs_eq_iff {α : Type*} (F : ℕ → α) (i j : ℕ) : rgs F i = rgs F j ↔ F i = F j := by
  constructor
  · intro hr
    by_contra hne
    have key : ∀ a b : ℕ, F a ≠ F b → firstIdx F a < firstIdx F b → rgs F a < rgs F b := by
      intro a b _ hab
      unfold rgs
      have hsub : (Finset.range (firstIdx F a + 1)).image F ⊆ (Finset.range (firstIdx F b)).image F :=
        Finset.image_subset_image (Finset.range_subset_range.mpr (by omega))
      have hnot : F (firstIdx F b) ∉ (Finset.range (firstIdx F b)).image F := by
        simp only [Finset.mem_image, Finset.mem_range, not_exists, not_and]
        intro k hk e
        have := firstIdx_min F b k (e.trans (firstIdx_spec F b))
        omega
      rw [Finset.range_add_one (n := firstIdx F b), Finset.image_insert,
        Finset.card_insert_of_notMem hnot]
      exact Nat.lt_succ_of_le (Finset.card_le_card hsub)
    have hfi : firstIdx F i ≠ firstIdx F j := by
      intro e
      apply hne
      rw [← firstIdx_spec F i, e, firstIdx_spec F j]
    rcases Nat.lt_or_gt_of_ne hfi with hlt | hlt
    · have := key i j hne hlt; omega
    · have := key j i (Ne.symm hne) hlt; omega
  · intro e
    unfold rgs
    rw [firstIdx_congr F F i j (fun k => by rw [e])]

theorem aux_pos : ∀ n i : ℕ, 0 < A163511aux i n := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro i
    rw [A163511aux]
    split_ifs with h1 h2
    · exact (Nat.prime_nth_prime i).pos
    · exact Nat.mul_pos (Nat.prime_nth_prime i).pos (ih _ (by omega) i)
    · exact ih _ (by omega) (i + 1)

theorem A163511_pos (n : ℕ) : 0 < A163511 n := by
  unfold A163511
  split_ifs
  · exact Nat.one_pos
  · exact aux_pos n 0

end A366891Proof

open OMA.S_oeis_a366891 in
theorem OMA.solution : type_of% @OMA.S_oeis_a366891.main := by
  intro n
  unfold A366891
  apply A366891Proof.rgs_congr
  intro i j
  unfold A351040
  rw [A366891Proof.rgs_eq_iff]
  have hi := A366891Proof.A163511_pos i
  have hj := A366891Proof.A163511_pos j
  rw [Nat.sub_add_cancel hi, Nat.sub_add_cancel hj]
  rfl
