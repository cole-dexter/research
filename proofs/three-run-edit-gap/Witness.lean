/- Cole Dexter and GPT 6.2 Astra. Companion to Alfuraidan–Algarni–Echi,
   doi:10.1051/ita/2026020, §6. Rebuild with proofs/three-run-edit-gap/check.sh. -/
import ThreeRuns

/-! Moving each paired coordinate by the shortest block length attains the
three-run bound. -/

namespace ThreeRunGap

variable {α : Type*} [DecidableEq α]

/-- Pair i on the input with i+k on the output. -/
def shiftMatching (n k : ℕ) (hk : k ≤ n) : Matching n where
  length := n-k
  src := OrderEmbedding.ofStrictMono (fun i => ⟨i.val, by have := i.isLt; omega⟩)
    (fun _ _ h => h)
  dst := OrderEmbedding.ofStrictMono (fun i => ⟨i.val+k, by have := i.isLt; omega⟩)
    (fun _ _ h => by change _ + k < _ + k; exact Nat.add_lt_add_right h k)

/-- A shift by any k no larger than each run crosses each of the two
boundaries at precisely k distinct matched indices. -/
theorem short_shift_cross (a b c k : ℕ) (A B C : α) (hAB : A ≠ B) (hBC : B ≠ C)
    (ha : k ≤ a) (hb : k ≤ b) (hc : k ≤ c) :
    (shiftMatching (a+b+c) k (by omega)).cross (threeRuns a b c A B C) = 2*k := by
  let M := shiftMatching (a+b+c) k (by omega)
  let bad := Finset.univ.filter (fun i : Fin M.length =>
    threeRuns a b c A B C (M.src i) ≠ threeRuns a b c A B C (M.dst i))
  change bad.card = 2*k
  let f : Fin (2*k) → Fin M.length := fun j =>
    ⟨if j.val < k then a-k+j.val else a+b-k+(j.val-k), by
      change _ < a+b+c-k
      have hj := j.isLt
      split <;> omega⟩
  have hit (j : Fin (2*k)) : f j ∈ bad := by
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, ?_⟩
    change (if (f j).val < a then A else if (f j).val < a+b then B else C) ≠
      (if (f j).val+k < a then A else if (f j).val+k < a+b then B else C)
    have hj := j.isLt
    by_cases h : j.val < k
    · have v : (f j).val = a-k+j.val := if_pos h
      rw [v, if_pos (by omega), if_neg (by omega), if_pos (by omega)]
      exact hAB
    · have v : (f j).val = a+b-k+(j.val-k) := if_neg h
      rw [v, if_neg (by omega), if_pos (by omega), if_neg (by omega), if_neg (by omega)]
      exact hBC
  have injective : Function.Injective f := by
    intro i j hij
    have hi := i.isLt
    have hj := j.isLt
    have eq := congrArg Fin.val hij
    change (if i.val < k then a-k+i.val else a+b-k+(i.val-k)) =
      (if j.val < k then a-k+j.val else a+b-k+(j.val-k)) at eq
    apply Fin.ext
    split at eq <;> split at eq <;> omega
  have lower : 2*k ≤ bad.card := by
    simpa using Finset.card_le_card_of_injOn (s := Finset.univ) (t := bad)
      f (fun i _ => hit i) injective.injOn
  have upper : bad.card ≤ 2*k := by
    let g : Fin M.length → ℕ := fun i =>
      if i.val < a then i.val-(a-k) else k+(i.val-(a+b-k))
    have cover (i : Fin M.length) (h : i ∈ bad) :
        a-k ≤ i.val ∧ i.val < a ∨ a+b-k ≤ i.val ∧ i.val < a+b := by
      have ne := (Finset.mem_filter.mp h).2
      change (if i.val < a then A else if i.val < a+b then B else C) ≠
        (if i.val+k < a then A else if i.val+k < a+b then B else C) at ne
      by_contra outside
      have h1 : i.val < a ↔ i.val+k < a := by omega
      have h2 : i.val < a+b ↔ i.val+k < a+b := by omega
      exact ne (by simp only [h1, h2])
    rw [← Finset.card_range (2*k)]
    apply Finset.card_le_card_of_injOn g
    · intro i hi
      have h := cover i hi
      apply Finset.mem_range.mpr
      dsimp [g]
      split <;> omega
    · intro i hi j hj eq
      have hi' := cover i hi
      have hj' := cover j hj
      dsimp [g] at eq
      apply Fin.ext
      split at eq <;> split at eq <;> omega
  omega

/-- The Hamming--Levenshtein gap of any word with three adjacent
constant blocks of distinct consecutive letters is the shortest block length.
The outer letters may coincide. -/
theorem threeRuns_hl (a b c : ℕ) (A B C : α) (hAB : A ≠ B) (hBC : B ≠ C) :
    hl (threeRuns a b c A B C) = min a (min b c) := by
  let : Nontrivial α := ⟨⟨A, B, hAB⟩⟩
  let k := min a (min b c)
  let u := threeRuns a b c A B C
  change hl u = k
  rw [hl_eq_alignmentGap]
  apply le_antisymm
  · obtain ⟨M, hM⟩ := exists_best_alignment u
    have h := threeRuns_cross_le a b c A B C M
    change M.cross u ≤ M.skips+k at h
    omega
  · let M := shiftMatching (a+b+c) k (by dsimp [k]; omega)
    have h := short_shift_cross a b c k A B C hAB hBC (by dsimp [k]; omega)
      (by dsimp [k]; omega) (by dsimp [k]; omega)
    change M.cross u = 2*k at h
    have skips : M.skips = k := by
      change a+b+c-(a+b+c-k) = k
      dsimp [k]
      omega
    have score := score_le_alignmentGap M u
    omega

#print axioms short_shift_cross
#print axioms threeRuns_hl

end ThreeRunGap
