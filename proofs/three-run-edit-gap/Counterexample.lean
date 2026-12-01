/- Cole Dexter and GPT 6.2 Astra. Companion to Alfuraidan–Algarni–Echi,
   doi:10.1051/ita/2026020, §6. Rebuild with proofs/three-run-edit-gap/check.sh. -/
import ThreeRuns

/-! A ternary counterexample to Alfuraidan--Algarni--Echi, Conjecture 6.4. -/

namespace ThreeRunGap.Counterexample

/-- The word aabcaabb, written over the alphabet {0, 1, 2}. -/
def word : Fin 8 → Fin 3 := ![0, 0, 1, 2, 0, 0, 1, 1]

/-- Select the first six input positions and the final six output positions. -/
def shiftTwo : Matching 8 where
  length := 6
  src := OrderEmbedding.ofStrictMono (fun i => ⟨i.val, by omega⟩)
    (fun _ _ h => h)
  dst := OrderEmbedding.ofStrictMono (fun i => ⟨i.val+2, by omega⟩)
    (fun i j h => show i.val + 2 < j.val + 2 by omega)

theorem shiftTwo_score : shiftTwo.cross word - shiftTwo.skips = 4 := by decide

private theorem adjacency_count :
    (Finset.univ.filter (fun i : Fin 7 => word i.castSucc ≠ word i.succ)).card = 4 := by
  decide

/-- The number of runs is one plus the number of adjacent changes. -/
theorem five_runs :
    1 + (Finset.univ.filter (fun i : Fin 7 => word i.castSucc ≠ word i.succ)).card = 5 := by
  rw [adjacency_count]

/-- The weaker necessary requirement on the first three prescribed double
blocks in Definition 4.4. Their starts are disjoint and in increasing order,
and consecutive base letters must differ by Definition 4.2. -/
def hasThreeCoreBlocks (u : Fin 8 → Fin 3) : Prop :=
  ∃ i j k : Fin 7, i.val+2 ≤ j.val ∧ j.val+2 ≤ k.val ∧
    u i.castSucc = u i.succ ∧ u j.castSucc = u j.succ ∧ u k.castSucc = u k.succ ∧
    u i.castSucc ≠ u j.castSucc ∧ u j.castSucc ≠ u k.castSucc

theorem no_three_core_blocks : ¬hasThreeCoreBlocks word := by
  unfold hasThreeCoreBlocks
  decide

/-- This bound is particular to a single word, and quantifies over every
monotone matching, so it does not depend on a numerical alignment procedure. -/
theorem all_scores_le (M : Matching 8) : M.cross word - M.skips ≤ 4 := by
  have hc : M.cross word ≤ M.length := by
    simpa [Matching.cross, Pairing.subst] using Finset.card_filter_le
      (Finset.univ : Finset (Fin M.length)) (fun i => word (M.src i) ≠ word (M.dst i))
  have len : M.length ≤ 8 := by simpa using Fintype.card_le_of_injective M.src M.src.injective
  change M.cross word - (8-M.length) ≤ 4
  by_cases h : M.length ≤ 6
  · omega
  have h78 : M.length = 7 ∨ M.length = 8 := by omega
  obtain ⟨l, f, g⟩ := M
  rcases h78 with h7 | h8
  · change l = 7 at h7
    subst l
    let bad := Finset.univ.filter (fun i : Fin 7 => word (f i) ≠ word (g i))
    have incl : bad ⊆ Finset.univ.filter (fun i : Fin 7 => word i.castSucc ≠ word i.succ) := by
      intro i hi
      have hm := (Finset.mem_filter.mp hi).2
      have hf := rank_bounds f i
      have hg := rank_bounds g i
      have options (k : Fin 8) (hk : i.val ≤ k.val ∧ k.val ≤ i.val+(8-7)) :
          k = i.castSucc ∨ k = i.succ := by
        by_cases hki : k.val = i.val
        · exact Or.inl (Fin.ext hki)
        · exact Or.inr (Fin.ext (show k.val = i.val+1 by omega))
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        rcases options _ hf with hf | hf <;> rcases options _ hg with hg | hg <;>
          simp only [hf, hg] at hm <;> exact (by tauto)⟩
    have hb := (Finset.card_le_card incl).trans_eq adjacency_count
    change bad.card - (8-7) ≤ 4
    omega
  · change l = 8 at h8
    subst l
    have heq (i : Fin 8) : f i = g i := by
      have hf := rank_bounds f i
      have hg := rank_bounds g i
      apply Fin.ext
      omega
    simp [Matching.cross, Pairing.subst, heq]

/-- The source question concerns strings of length n whose gap is n-4 and
which have at most n-3 runs. Both conditions hold, and even the necessary
three-block part of the proposed conclusion fails. -/
theorem disproving_word :
    hl word = 4 ∧
    1 + (Finset.univ.filter (fun i : Fin 7 => word i.castSucc ≠ word i.succ)).card = 5 ∧
    ¬hasThreeCoreBlocks word := by
  refine ⟨?_, five_runs, no_three_core_blocks⟩
  rw [hl_eq_alignmentGap]
  have lower := score_le_alignmentGap shiftTwo word
  rw [shiftTwo_score] at lower
  obtain ⟨M, hM⟩ := exists_best_alignment word
  exact le_antisymm (hM ▸ all_scores_le M) lower

#print axioms disproving_word

end ThreeRunGap.Counterexample
