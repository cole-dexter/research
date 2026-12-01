/- Cole Dexter and GPT 6.2 Astra. Companion to Alfuraidan–Algarni–Echi,
   doi:10.1051/ita/2026020, §6. Rebuild with proofs/three-run-edit-gap/check.sh. -/
import Alignment

/-! The two run boundaries confine all disagreements to short intervals
of the common index set of an increasing alignment. -/

namespace ThreeRunGap

variable {α : Type*} [DecidableEq α]

/-- A word in three consecutive constant blocks. -/
def threeRuns (a b c : ℕ) (A B C : α) (i : Fin (a+b+c)) : α :=
  if i.val < a then A else if i.val < a+b then B else C

private theorem rank_lower {l n : ℕ} (f : Fin l ↪o Fin n) (i : Fin l) :
    i.val ≤ (f i).val := by
  cases l with
  | zero => exact Fin.elim0 i
  | succ l =>
    induction i using Fin.induction with
    | zero => exact Nat.zero_le _
    | succ i ih =>
      have inc : (f i.castSucc).val < (f i.succ).val := f.strictMono i.castSucc_lt_succ
      exact Nat.succ_le_of_lt (lt_of_le_of_lt ih inc)

/-- The j-th aligned position is displaced from rank j by at most the
number of skipped positions. -/
theorem rank_bounds {l n : ℕ} (f : Fin l ↪o Fin n) (i : Fin l) :
    i.val ≤ (f i).val ∧ (f i).val ≤ i.val+(n-l) := by
  refine ⟨rank_lower f i, ?_⟩
  let revf : Fin l ↪o Fin n := OrderEmbedding.ofStrictMono (fun j => (f j.rev).rev)
    ((Fin.rev_strictAnti.comp_strictMono f.strictMono).comp Fin.rev_strictAnti)
  have tail := rank_lower revf i.rev
  change i.rev.val ≤ (f i.rev.rev).rev.val at tail
  simp only [Fin.rev_rev, Fin.val_rev] at tail
  have hi := i.isLt
  have hf := (f i).isLt
  omega

private theorem window_card {l : ℕ} (s : Finset (Fin l)) (lo hi : ℕ)
    (inside : ∀ i ∈ s, lo ≤ i.val ∧ i.val < hi) :
    s.card ≤ hi - lo := by
  rw [← Nat.card_Ico]
  apply Finset.card_le_card_of_injOn Fin.val
  · exact fun i hi => Finset.mem_Ico.mpr (inside i hi)
  · exact Fin.val_injective.injOn

/-- For every increasing equal-length alignment, the excess of unlike-letter
pairs over skipped positions is bounded by each of the three block lengths.
No distinctness hypothesis on the block letters is required. -/
theorem threeRuns_cross_le (a b c : ℕ) (A B C : α) (M : Matching (a+b+c)) :
    M.cross (threeRuns a b c A B C) ≤ M.skips + min a (min b c) := by
  let k := M.skips
  let bad := Finset.univ.filter (fun i : Fin M.length =>
    threeRuns a b c A B C (M.src i) ≠ threeRuns a b c A B C (M.dst i))
  let win (d : ℕ) := Finset.univ.filter (fun i : Fin M.length => i.val < d ∧ d ≤ i.val+k)
  change bad.card ≤ k + min a (min b c)
  have split : bad ⊆ win a ∪ win (a+b) := by
    intro i hi
    have h := (Finset.mem_filter.mp hi).2
    have hs := rank_bounds M.src i
    have ht := rank_bounds M.dst i
    change i.val ≤ (M.src i).val ∧ (M.src i).val ≤ i.val+k at hs
    change i.val ≤ (M.dst i).val ∧ (M.dst i).val ≤ i.val+k at ht
    simp only [win, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    by_contra outside
    have left : (M.src i).val < a ↔ (M.dst i).val < a := by omega
    have right : (M.src i).val < a+b ↔ (M.dst i).val < a+b := by omega
    exact h (by simp only [threeRuns, left, right])
  have short (d : ℕ) : (win d).card ≤ k := by
    have h := window_card (win d) (d-k) d (by
      intro i hi
      have h := (Finset.mem_filter.mp hi).2
      omega)
    omega
  have first : (win a).card ≤ a := by
    apply le_trans (window_card (win a) 0 a (fun _ hi =>
      ⟨Nat.zero_le _, (Finset.mem_filter.mp hi).2.1⟩))
    omega
  have last : (win (a+b)).card ≤ c := by
    have len : M.length ≤ a+b+c := by simpa using Fintype.card_le_of_injective M.src M.src.injective
    have hk : k = a+b+c-M.length := rfl
    have h := window_card (win (a+b)) (a+b-k) M.length (by
      intro i hi
      have h := (Finset.mem_filter.mp hi).2
      exact ⟨by omega, i.isLt⟩)
    omega
  have span : bad.card ≤ b+k := by
    have h := window_card bad (a-k) (a+b) (by
      intro i hi
      rcases Finset.mem_union.mp (split hi) with hi | hi
      all_goals
        have h := (Finset.mem_filter.mp hi).2
        omega)
    omega
  have hsum := (Finset.card_le_card split).trans (Finset.card_union_le _ _)
  have h₁ := short a
  have h₂ := short (a+b)
  omega

#print axioms threeRuns_cross_le

end ThreeRunGap
