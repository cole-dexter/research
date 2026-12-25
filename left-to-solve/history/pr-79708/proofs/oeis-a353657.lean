import OMAStatements.S_oeis_a353657

namespace OMA.Aux_oeis_a353657
open OMA.S_oeis_a353657

theorem lucas_eq (n : ℕ) : lucas (n + 1) = Nat.fib n + Nat.fib (n + 2) := by
  show Nat.fib (n + 1 - 1) + Nat.fib (n + 1 + 1) = Nat.fib n + Nat.fib (n + 2)
  rw [Nat.add_sub_cancel]

theorem lucas_mono {i j : ℕ} (hi : 1 ≤ i) (h : i ≤ j) : lucas i ≤ lucas j := by
  obtain ⟨i, rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
  obtain ⟨j, rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
  rw [lucas_eq, lucas_eq]
  have := Nat.fib_mono (show i ≤ j by omega)
  have := Nat.fib_mono (show i + 2 ≤ j + 2 by omega)
  omega

theorem le_lucas {k : ℕ} (hk : 1 ≤ k) : k ≤ lucas k := by
  obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  rw [lucas_eq]
  have := Nat.le_fib_add_one (k + 2)
  have := Nat.fib_add_two (n := k)
  have : 0 < Nat.fib (k + 1) := Nat.fib_pos.mpr (by omega)
  omega

theorem gFib_eq {k n : ℕ} (hk : 2 ≤ k) (h1 : Nat.fib k ≤ n) (h2 : n < Nat.fib (k + 1)) :
    gFib n = Nat.fib k := by
  apply le_antisymm
  · apply Finset.sup_le
    intro j hj
    simp only [Finset.mem_filter, Finset.mem_range] at hj
    apply Nat.fib_mono
    by_contra hc
    have := Nat.fib_mono (show k + 1 ≤ j by omega)
    omega
  · apply Finset.le_sup (f := Nat.fib)
    simp only [Finset.mem_filter, Finset.mem_range]
    have := Nat.le_fib_add_one k
    exact ⟨by omega, hk, h1⟩

theorem gLucas_eq {k n : ℕ} (hk : 1 ≤ k) (h1 : lucas k ≤ n) (h2 : n < lucas (k + 1)) :
    gLucas n = lucas k := by
  apply le_antisymm
  · apply Finset.sup_le
    intro j hj
    simp only [Finset.mem_filter, Finset.mem_range] at hj
    apply lucas_mono hj.2.1
    by_contra hc
    have := lucas_mono (show 1 ≤ k + 1 by omega) (show k + 1 ≤ j by omega)
    omega
  · apply Finset.le_sup (f := lucas)
    simp only [Finset.mem_filter, Finset.mem_range]
    have := le_lucas hk
    exact ⟨by omega, hk, h1⟩

theorem gFib_pos {n : ℕ} (h : 0 < n) : 1 ≤ gFib n := by
  have : Nat.fib 2 ≤ gFib n := by
    apply Finset.le_sup (f := Nat.fib)
    simp only [Finset.mem_filter, Finset.mem_range]
    exact ⟨by omega, le_rfl, by simp; omega⟩
  simpa using this

theorem gLucas_pos {n : ℕ} (h : 0 < n) : 1 ≤ gLucas n := by
  have : lucas 1 ≤ gLucas n := by
    apply Finset.le_sup (f := lucas)
    simp only [Finset.mem_filter, Finset.mem_range]
    exact ⟨by omega, le_rfl, by rw [lucas_eq]; simp; omega⟩
  have e : lucas 1 = 1 := by rw [lucas_eq]; simp
  omega

theorem g_pos (b : Bool) {n : ℕ} (h : 0 < n) : 1 ≤ (if b then gFib n else gLucas n) := by
  cases b
  · simpa using gLucas_pos h
  · simpa using gFib_pos h

theorem cnt_fuel : ∀ (f g : ℕ) (b : Bool) (n : ℕ), n ≤ f → n ≤ g → cnt f b n = cnt g b n
  | 0, g, b, n, hf, hg => by
    obtain rfl : n = 0 := by omega
    cases g <;> simp [cnt]
  | f + 1, 0, b, n, hf, hg => by
    obtain rfl : n = 0 := by omega
    simp [cnt]
  | f + 1, g + 1, b, n, hf, hg => by
    by_cases hn : n = 0
    · subst hn; simp [cnt]
    · have := g_pos b (Nat.pos_of_ne_zero hn)
      simp only [cnt, hn, if_false]
      rw [cnt_fuel f g (!b) _ (by omega) (by omega)]

def FL (n : ℕ) : ℕ := cnt n true n

def LF (n : ℕ) : ℕ := cnt n false n

theorem numFL_pos {n : ℕ} (h : 0 < n) : FL n = 1 + LF (n - gFib n) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have := gFib_pos h
  unfold FL LF
  simp only [cnt, Nat.add_one_ne_zero, if_false, Bool.not_true, if_true]
  rw [cnt_fuel m (m + 1 - gFib (m + 1)) false _ (by omega) le_rfl]

theorem numLF_pos {n : ℕ} (h : 0 < n) : LF n = 1 + FL (n - gLucas n) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have := gLucas_pos h
  unfold FL LF
  simp only [cnt, Nat.add_one_ne_zero, Bool.not_false, Bool.false_eq_true, ↓reduceIte]
  rw [cnt_fuel m (m + 1 - gLucas (m + 1)) true _ (by omega) le_rfl]

theorem numFL_zero : FL 0 = 0 := by simp [FL, cnt]

theorem numLF_zero : LF 0 = 0 := by simp [LF, cnt]

theorem a_eq (n : ℕ) : a n = (FL n : ℤ) - LF n := rfl

theorem zero_family (k : ℕ) : a (lucas (k + 5) + Nat.fib (k + 2)) = 0 := by
  have e6 : lucas (k + 6) = Nat.fib (k + 5) + Nat.fib (k + 7) := lucas_eq (k + 5)
  have e5 : lucas (k + 5) = Nat.fib (k + 4) + Nat.fib (k + 6) := lucas_eq (k + 4)
  have e4 : lucas (k + 4) = Nat.fib (k + 3) + Nat.fib (k + 5) := lucas_eq (k + 3)
  have e3 : lucas (k + 3) = Nat.fib (k + 2) + Nat.fib (k + 4) := lucas_eq (k + 2)
  have f3 : Nat.fib (k + 3) = Nat.fib (k + 1) + Nat.fib (k + 2) := Nat.fib_add_two
  have f4 : Nat.fib (k + 4) = Nat.fib (k + 2) + Nat.fib (k + 3) := Nat.fib_add_two
  have f5 : Nat.fib (k + 5) = Nat.fib (k + 3) + Nat.fib (k + 4) := Nat.fib_add_two
  have f6 : Nat.fib (k + 6) = Nat.fib (k + 4) + Nat.fib (k + 5) := Nat.fib_add_two
  have f7 : Nat.fib (k + 7) = Nat.fib (k + 5) + Nat.fib (k + 6) := Nat.fib_add_two
  have fpos : 0 < Nat.fib (k + 1) := Nat.fib_pos.mpr (by omega)
  have fpos2 : 0 < Nat.fib (k + 2) := Nat.fib_pos.mpr (by omega)
  have hL : LF (lucas (k + 5) + Nat.fib (k + 2)) = 2 := by
    rw [numLF_pos (by omega), gLucas_eq (k := k + 5) (by omega) (by omega)
      (by show _ < lucas (k + 6); omega)]
    rw [show lucas (k + 5) + Nat.fib (k + 2) - lucas (k + 5) = Nat.fib (k + 2) by omega]
    rw [numFL_pos (by omega), gFib_eq (k := k + 2) (by omega) le_rfl
      (by show _ < Nat.fib (k + 3); omega)]
    rw [Nat.sub_self, numLF_zero]
  have hF : FL (lucas (k + 5) + Nat.fib (k + 2)) = 2 := by
    rw [numFL_pos (by omega), gFib_eq (k := k + 6) (by omega) (by omega)
      (by show _ < Nat.fib (k + 7); omega)]
    rw [show lucas (k + 5) + Nat.fib (k + 2) - Nat.fib (k + 6) = lucas (k + 3) by omega]
    rw [numLF_pos (by omega), gLucas_eq (k := k + 3) (by omega) le_rfl
      (by show _ < lucas (k + 4); omega)]
    rw [Nat.sub_self, numFL_zero]
  simp [a_eq, hL, hF]

/-- One step of the family with a(n) going to minus infinity. -/
theorem step_family (k s : ℕ) (hs : s < Nat.fib (k + 4)) (hpos : 1 ≤ s) :
    Nat.fib (k + 13) + lucas (k + 8) + s < Nat.fib (k + 14) ∧
    FL (Nat.fib (k + 13) + lucas (k + 8) + s) = 2 + FL s ∧
    LF (Nat.fib (k + 13) + lucas (k + 8) + s) = 4 + LF s := by
  have f2 : Nat.fib (k + 2) = Nat.fib k + Nat.fib (k + 1) := Nat.fib_add_two
  have f3 : Nat.fib (k + 3) = Nat.fib (k + 1) + Nat.fib (k + 2) := Nat.fib_add_two
  have f4 : Nat.fib (k + 4) = Nat.fib (k + 2) + Nat.fib (k + 3) := Nat.fib_add_two
  have f5 : Nat.fib (k + 5) = Nat.fib (k + 3) + Nat.fib (k + 4) := Nat.fib_add_two
  have f6 : Nat.fib (k + 6) = Nat.fib (k + 4) + Nat.fib (k + 5) := Nat.fib_add_two
  have f7 : Nat.fib (k + 7) = Nat.fib (k + 5) + Nat.fib (k + 6) := Nat.fib_add_two
  have f8 : Nat.fib (k + 8) = Nat.fib (k + 6) + Nat.fib (k + 7) := Nat.fib_add_two
  have f9 : Nat.fib (k + 9) = Nat.fib (k + 7) + Nat.fib (k + 8) := Nat.fib_add_two
  have f10 : Nat.fib (k + 10) = Nat.fib (k + 8) + Nat.fib (k + 9) := Nat.fib_add_two
  have f11 : Nat.fib (k + 11) = Nat.fib (k + 9) + Nat.fib (k + 10) := Nat.fib_add_two
  have f12 : Nat.fib (k + 12) = Nat.fib (k + 10) + Nat.fib (k + 11) := Nat.fib_add_two
  have f13 : Nat.fib (k + 13) = Nat.fib (k + 11) + Nat.fib (k + 12) := Nat.fib_add_two
  have f14 : Nat.fib (k + 14) = Nat.fib (k + 12) + Nat.fib (k + 13) := Nat.fib_add_two
  have e6 : lucas (k + 6) = Nat.fib (k + 5) + Nat.fib (k + 7) := lucas_eq (k + 5)
  have e7 : lucas (k + 7) = Nat.fib (k + 6) + Nat.fib (k + 8) := lucas_eq (k + 6)
  have e8 : lucas (k + 8) = Nat.fib (k + 7) + Nat.fib (k + 9) := lucas_eq (k + 7)
  have e9 : lucas (k + 9) = Nat.fib (k + 8) + Nat.fib (k + 10) := lucas_eq (k + 8)
  have e11 : lucas (k + 11) = Nat.fib (k + 10) + Nat.fib (k + 12) := lucas_eq (k + 10)
  have e12 : lucas (k + 12) = Nat.fib (k + 11) + Nat.fib (k + 13) := lucas_eq (k + 11)
  have fpos : 0 < Nat.fib (k + 1) := Nat.fib_pos.mpr (by omega)
  refine ⟨by omega, ?_, ?_⟩
  · rw [numFL_pos (by omega), gFib_eq (k := k + 13) (by omega) (by omega)
      (by show _ < Nat.fib (k + 14); omega)]
    rw [show Nat.fib (k + 13) + lucas (k + 8) + s - Nat.fib (k + 13) = lucas (k + 8) + s by omega]
    rw [numLF_pos (by omega), gLucas_eq (k := k + 8) (by omega) (by omega)
      (by show _ < lucas (k + 9); omega)]
    rw [show lucas (k + 8) + s - lucas (k + 8) = s by omega]
    omega
  · rw [numLF_pos (by omega), gLucas_eq (k := k + 11) (by omega) (by omega)
      (by show _ < lucas (k + 12); omega)]
    rw [show Nat.fib (k + 13) + lucas (k + 8) + s - lucas (k + 11) =
      Nat.fib (k + 10) + (lucas (k + 6) + (Nat.fib (k + 6) + s)) by omega]
    rw [numFL_pos (by omega), gFib_eq (k := k + 10) (by omega) (by omega)
      (by show _ < Nat.fib (k + 11); omega)]
    rw [show Nat.fib (k + 10) + (lucas (k + 6) + (Nat.fib (k + 6) + s)) - Nat.fib (k + 10) =
      lucas (k + 6) + (Nat.fib (k + 6) + s) by omega]
    rw [numLF_pos (by omega), gLucas_eq (k := k + 6) (by omega) (by omega)
      (by show _ < lucas (k + 7); omega)]
    rw [show lucas (k + 6) + (Nat.fib (k + 6) + s) - lucas (k + 6) = Nat.fib (k + 6) + s by omega]
    rw [numFL_pos (by omega), gFib_eq (k := k + 6) (by omega) (by omega)
      (by show _ < Nat.fib (k + 7); omega)]
    rw [show Nat.fib (k + 6) + s - Nat.fib (k + 6) = s by omega]
    omega

/-- The family with a(n) going to plus infinity. -/
theorem up_family (k s : ℕ) (hs : s < Nat.fib (k + 4)) (hpos : 1 ≤ s) :
    LF (lucas (k + 10) + s) = 1 + FL s ∧
    FL (lucas (k + 10) + s) = 3 + LF s := by
  have f2 : Nat.fib (k + 2) = Nat.fib k + Nat.fib (k + 1) := Nat.fib_add_two
  have f3 : Nat.fib (k + 3) = Nat.fib (k + 1) + Nat.fib (k + 2) := Nat.fib_add_two
  have f4 : Nat.fib (k + 4) = Nat.fib (k + 2) + Nat.fib (k + 3) := Nat.fib_add_two
  have f5 : Nat.fib (k + 5) = Nat.fib (k + 3) + Nat.fib (k + 4) := Nat.fib_add_two
  have f6 : Nat.fib (k + 6) = Nat.fib (k + 4) + Nat.fib (k + 5) := Nat.fib_add_two
  have f7 : Nat.fib (k + 7) = Nat.fib (k + 5) + Nat.fib (k + 6) := Nat.fib_add_two
  have f8 : Nat.fib (k + 8) = Nat.fib (k + 6) + Nat.fib (k + 7) := Nat.fib_add_two
  have f9 : Nat.fib (k + 9) = Nat.fib (k + 7) + Nat.fib (k + 8) := Nat.fib_add_two
  have f10 : Nat.fib (k + 10) = Nat.fib (k + 8) + Nat.fib (k + 9) := Nat.fib_add_two
  have f11 : Nat.fib (k + 11) = Nat.fib (k + 9) + Nat.fib (k + 10) := Nat.fib_add_two
  have f12 : Nat.fib (k + 12) = Nat.fib (k + 10) + Nat.fib (k + 11) := Nat.fib_add_two
  have e7 : lucas (k + 7) = Nat.fib (k + 6) + Nat.fib (k + 8) := lucas_eq (k + 6)
  have e8 : lucas (k + 8) = Nat.fib (k + 7) + Nat.fib (k + 9) := lucas_eq (k + 7)
  have e10 : lucas (k + 10) = Nat.fib (k + 9) + Nat.fib (k + 11) := lucas_eq (k + 9)
  have e11 : lucas (k + 11) = Nat.fib (k + 10) + Nat.fib (k + 12) := lucas_eq (k + 10)
  have fpos : 0 < Nat.fib (k + 1) := Nat.fib_pos.mpr (by omega)
  constructor
  · rw [numLF_pos (by omega), gLucas_eq (k := k + 10) (by omega) (by omega)
      (by show _ < lucas (k + 11); omega)]
    rw [show lucas (k + 10) + s - lucas (k + 10) = s by omega]
  · rw [numFL_pos (by omega), gFib_eq (k := k + 11) (by omega) (by omega)
      (by show _ < Nat.fib (k + 12); omega)]
    rw [show lucas (k + 10) + s - Nat.fib (k + 11) = lucas (k + 7) + (Nat.fib (k + 5) + s) by omega]
    rw [numLF_pos (by omega), gLucas_eq (k := k + 7) (by omega) (by omega)
      (by show _ < lucas (k + 8); omega)]
    rw [show lucas (k + 7) + (Nat.fib (k + 5) + s) - lucas (k + 7) = Nat.fib (k + 5) + s by omega]
    rw [numFL_pos (by omega), gFib_eq (k := k + 5) (by omega) (by omega)
      (by show _ < Nat.fib (k + 6); omega)]
    rw [show Nat.fib (k + 5) + s - Nat.fib (k + 5) = s by omega]
    omega

/-- S 0 = 2 and S (j + 1) = F(10 j + 13) + L(10 j + 8) + S j. -/
def S : ℕ → ℕ
  | 0 => 2
  | j + 1 => Nat.fib (10 * j + 13) + lucas (10 * j + 8) + S j

theorem S_spec (j : ℕ) : 1 ≤ S j ∧ S j < Nat.fib (10 * j + 4) ∧
    FL (S j) = 2 * j + 1 ∧ LF (S j) = 4 * j + 2 := by
  induction j with
  | zero =>
    have h2 : gFib 2 = 2 := gFib_eq (k := 3) (by omega) (by decide) (by decide)
    have h1 : gFib 1 = 1 := gFib_eq (k := 2) (by omega) (by decide) (by decide)
    have l2 : gLucas 2 = 1 := gLucas_eq (k := 1) (by omega) (by decide) (by decide)
    refine ⟨by simp [S], by simp [S]; decide, ?_, ?_⟩
    · simp only [S]
      rw [numFL_pos (by omega), h2, Nat.sub_self, numLF_zero]
    · simp only [S]
      rw [numLF_pos (by omega), l2, show 2 - 1 = 1 from rfl, numFL_pos (by omega), h1,
        Nat.sub_self, numLF_zero]
  | succ j ih =>
    obtain ⟨hp, hs, hF, hL⟩ := ih
    obtain ⟨b, eF, eL⟩ := step_family (10 * j) (S j) hs hp
    have : S (j + 1) = Nat.fib (10 * j + 13) + lucas (10 * j + 8) + S j := rfl
    rw [this, show 10 * (j + 1) + 4 = 10 * j + 14 by ring, eF, eL, hF, hL]
    omega

end OMA.Aux_oeis_a353657

open OMA.S_oeis_a353657 OMA.Aux_oeis_a353657 in
theorem OMA.solution : type_of% @OMA.S_oeis_a353657.main := by
  refine ⟨?_, ?_, ?_⟩
  · have hmono : StrictMono (fun k => lucas (k + 5) + Nat.fib (k + 2)) := by
      apply strictMono_nat_of_lt_succ
      intro k
      have e6 : lucas (k + 6) = Nat.fib (k + 5) + Nat.fib (k + 7) := lucas_eq (k + 5)
      have e5 : lucas (k + 5) = Nat.fib (k + 4) + Nat.fib (k + 6) := lucas_eq (k + 4)
      have f3 : Nat.fib (k + 3) = Nat.fib (k + 1) + Nat.fib (k + 2) := Nat.fib_add_two
      have f7 : Nat.fib (k + 7) = Nat.fib (k + 5) + Nat.fib (k + 6) := Nat.fib_add_two
      have f5 : Nat.fib (k + 5) = Nat.fib (k + 3) + Nat.fib (k + 4) := Nat.fib_add_two
      have fpos : 0 < Nat.fib (k + 1) := Nat.fib_pos.mpr (by omega)
      have fpos5 : 0 < Nat.fib (k + 5) := Nat.fib_pos.mpr (by omega)
      show lucas (k + 5) + Nat.fib (k + 2) < lucas (k + 6) + Nat.fib (k + 3)
      omega
    refine Set.infinite_of_injective_forall_mem hmono.injective ?_
    intro k
    refine ⟨?_, zero_family k⟩
    have e5 : lucas (k + 5) = Nat.fib (k + 4) + Nat.fib (k + 6) := lucas_eq (k + 4)
    have fpos : 0 < Nat.fib (k + 4) := Nat.fib_pos.mpr (by omega)
    show 1 ≤ lucas (k + 5) + Nat.fib (k + 2)
    omega
  · intro M
    obtain ⟨hp, hs, hF, hL⟩ := S_spec M.natAbs
    obtain ⟨eL, eF⟩ := up_family (10 * M.natAbs) (S M.natAbs) hs hp
    refine ⟨lucas (10 * M.natAbs + 10) + S M.natAbs, by omega, ?_⟩
    simp only [a_eq, eL, eF, hF, hL]
    push_cast
    have h1 : M ≤ |M| := le_abs_self M
    have h2 : -M ≤ |M| := neg_le_abs M
    omega
  · intro M
    obtain ⟨hp, -, hF, hL⟩ := S_spec M.natAbs
    refine ⟨S M.natAbs, hp, ?_⟩
    simp only [a_eq, hF, hL]
    push_cast
    have h1 : M ≤ |M| := le_abs_self M
    have h2 : -M ≤ |M| := neg_le_abs M
    omega

-- The statement statements/oeis-a353657.lean is now merged upstream; this proof was re-checked against it (tools/check.sh: accepted).
