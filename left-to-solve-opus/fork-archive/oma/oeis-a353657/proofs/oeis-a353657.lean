import OMAStatements.S_oeis_a353657

namespace OMA.Aux_oeis_a353657
open OMA.S_oeis_a353657

theorem lucas_eq (n : ℕ) : lucas (n + 1) = Nat.fib n + Nat.fib (n + 2) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 => rfl
    | 1 => rfl
    | k + 2 =>
      rw [show k + 2 + 1 = (k + 1) + 2 from rfl, lucas, ih k (by omega), ih (k + 1) (by omega)]
      simp only [Nat.fib_add_two]; ring

theorem lucas_mono {i j : ℕ} (hi : 1 ≤ i) (h : i ≤ j) : lucas i ≤ lucas j := by
  obtain ⟨i, rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
  obtain ⟨j, rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
  rw [lucas_eq, lucas_eq]
  have := Nat.fib_mono (show i ≤ j by omega)
  have := Nat.fib_mono (show i + 2 ≤ j + 2 by omega)
  omega

theorem maxFib_eq {k n : ℕ} (hk : 2 ≤ k) (h1 : Nat.fib k ≤ n) (h2 : n < Nat.fib (k + 1)) :
    maxFib n = Nat.fib k := by
  apply IsGreatest.csSup_eq
  refine ⟨⟨⟨k, hk, rfl⟩, h1⟩, ?_⟩
  rintro m ⟨⟨j, hj, rfl⟩, hm⟩
  apply Nat.fib_mono
  by_contra hc
  have := Nat.fib_mono (show k + 1 ≤ j by omega)
  omega

theorem maxLucas_eq {k n : ℕ} (hk : 1 ≤ k) (h1 : lucas k ≤ n) (h2 : n < lucas (k + 1)) :
    maxLucas n = lucas k := by
  apply IsGreatest.csSup_eq
  refine ⟨⟨⟨k, hk, rfl⟩, h1⟩, ?_⟩
  rintro m ⟨⟨j, hj, rfl⟩, hm⟩
  apply lucas_mono hj
  by_contra hc
  have := lucas_mono (show 1 ≤ k + 1 by omega) (show k + 1 ≤ j by omega)
  omega

theorem numFL_pos {n : ℕ} (h : 0 < n) : numFL n = 1 + numLF (n - maxFib n) := by
  obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [numFL]

theorem numLF_pos {n : ℕ} (h : 0 < n) : numLF n = 1 + numFL (n - maxLucas n) := by
  obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [numLF]

theorem numFL_zero : numFL 0 = 0 := by rw [numFL]

theorem numLF_zero : numLF 0 = 0 := by rw [numLF]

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
  have hL : numLF (lucas (k + 5) + Nat.fib (k + 2)) = 2 := by
    rw [numLF_pos (by omega), maxLucas_eq (k := k + 5) (by omega) (by omega)
      (by show _ < lucas (k + 6); omega)]
    rw [show lucas (k + 5) + Nat.fib (k + 2) - lucas (k + 5) = Nat.fib (k + 2) by omega]
    rw [numFL_pos (by omega), maxFib_eq (k := k + 2) (by omega) le_rfl
      (by show _ < Nat.fib (k + 3); omega)]
    rw [Nat.sub_self, numLF_zero]
  have hF : numFL (lucas (k + 5) + Nat.fib (k + 2)) = 2 := by
    rw [numFL_pos (by omega), maxFib_eq (k := k + 6) (by omega) (by omega)
      (by show _ < Nat.fib (k + 7); omega)]
    rw [show lucas (k + 5) + Nat.fib (k + 2) - Nat.fib (k + 6) = lucas (k + 3) by omega]
    rw [numLF_pos (by omega), maxLucas_eq (k := k + 3) (by omega) le_rfl
      (by show _ < lucas (k + 4); omega)]
    rw [Nat.sub_self, numFL_zero]
  simp [a, hL, hF]

/-- One step of the family with a(n) going to minus infinity. -/
theorem step_family (k s : ℕ) (hs : s < Nat.fib (k + 4)) (hpos : 1 ≤ s) :
    Nat.fib (k + 13) + lucas (k + 8) + s < Nat.fib (k + 14) ∧
    numFL (Nat.fib (k + 13) + lucas (k + 8) + s) = 2 + numFL s ∧
    numLF (Nat.fib (k + 13) + lucas (k + 8) + s) = 4 + numLF s := by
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
  · rw [numFL_pos (by omega), maxFib_eq (k := k + 13) (by omega) (by omega)
      (by show _ < Nat.fib (k + 14); omega)]
    rw [show Nat.fib (k + 13) + lucas (k + 8) + s - Nat.fib (k + 13) = lucas (k + 8) + s by omega]
    rw [numLF_pos (by omega), maxLucas_eq (k := k + 8) (by omega) (by omega)
      (by show _ < lucas (k + 9); omega)]
    rw [show lucas (k + 8) + s - lucas (k + 8) = s by omega]
    omega
  · rw [numLF_pos (by omega), maxLucas_eq (k := k + 11) (by omega) (by omega)
      (by show _ < lucas (k + 12); omega)]
    rw [show Nat.fib (k + 13) + lucas (k + 8) + s - lucas (k + 11) =
      Nat.fib (k + 10) + (lucas (k + 6) + (Nat.fib (k + 6) + s)) by omega]
    rw [numFL_pos (by omega), maxFib_eq (k := k + 10) (by omega) (by omega)
      (by show _ < Nat.fib (k + 11); omega)]
    rw [show Nat.fib (k + 10) + (lucas (k + 6) + (Nat.fib (k + 6) + s)) - Nat.fib (k + 10) =
      lucas (k + 6) + (Nat.fib (k + 6) + s) by omega]
    rw [numLF_pos (by omega), maxLucas_eq (k := k + 6) (by omega) (by omega)
      (by show _ < lucas (k + 7); omega)]
    rw [show lucas (k + 6) + (Nat.fib (k + 6) + s) - lucas (k + 6) = Nat.fib (k + 6) + s by omega]
    rw [numFL_pos (by omega), maxFib_eq (k := k + 6) (by omega) (by omega)
      (by show _ < Nat.fib (k + 7); omega)]
    rw [show Nat.fib (k + 6) + s - Nat.fib (k + 6) = s by omega]
    omega

/-- The family with a(n) going to plus infinity. -/
theorem up_family (k s : ℕ) (hs : s < Nat.fib (k + 4)) (hpos : 1 ≤ s) :
    numLF (lucas (k + 10) + s) = 1 + numFL s ∧
    numFL (lucas (k + 10) + s) = 3 + numLF s := by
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
  · rw [numLF_pos (by omega), maxLucas_eq (k := k + 10) (by omega) (by omega)
      (by show _ < lucas (k + 11); omega)]
    rw [show lucas (k + 10) + s - lucas (k + 10) = s by omega]
  · rw [numFL_pos (by omega), maxFib_eq (k := k + 11) (by omega) (by omega)
      (by show _ < Nat.fib (k + 12); omega)]
    rw [show lucas (k + 10) + s - Nat.fib (k + 11) = lucas (k + 7) + (Nat.fib (k + 5) + s) by omega]
    rw [numLF_pos (by omega), maxLucas_eq (k := k + 7) (by omega) (by omega)
      (by show _ < lucas (k + 8); omega)]
    rw [show lucas (k + 7) + (Nat.fib (k + 5) + s) - lucas (k + 7) = Nat.fib (k + 5) + s by omega]
    rw [numFL_pos (by omega), maxFib_eq (k := k + 5) (by omega) (by omega)
      (by show _ < Nat.fib (k + 6); omega)]
    rw [show Nat.fib (k + 5) + s - Nat.fib (k + 5) = s by omega]
    omega

/-- S 0 = 2 and S (j + 1) = F(10 j + 13) + L(10 j + 8) + S j. -/
def S : ℕ → ℕ
  | 0 => 2
  | j + 1 => Nat.fib (10 * j + 13) + lucas (10 * j + 8) + S j

theorem S_spec (j : ℕ) : 1 ≤ S j ∧ S j < Nat.fib (10 * j + 4) ∧
    numFL (S j) = 2 * j + 1 ∧ numLF (S j) = 4 * j + 2 := by
  induction j with
  | zero =>
    have h2 : maxFib 2 = 2 := maxFib_eq (k := 3) (by omega) (by decide) (by decide)
    have h1 : maxFib 1 = 1 := maxFib_eq (k := 2) (by omega) (by decide) (by decide)
    have l2 : maxLucas 2 = 1 := maxLucas_eq (k := 1) (by omega) (by decide) (by decide)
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
    obtain ⟨hp, -, hF, hL⟩ := S_spec M.natAbs
    refine ⟨S M.natAbs, hp, ?_⟩
    simp only [a, hF, hL]
    push_cast
    have h1 : M ≤ |M| := le_abs_self M
    have h2 : -M ≤ |M| := neg_le_abs M
    omega
  · intro M
    obtain ⟨hp, hs, hF, hL⟩ := S_spec M.natAbs
    obtain ⟨eL, eF⟩ := up_family (10 * M.natAbs) (S M.natAbs) hs hp
    refine ⟨lucas (10 * M.natAbs + 10) + S M.natAbs, by omega, ?_⟩
    simp only [a, eL, eF, hF, hL]
    push_cast
    have h1 : M ≤ |M| := le_abs_self M
    have h2 : -M ≤ |M| := neg_le_abs M
    omega
