import OMAStatements.S_oeis_a153010

namespace OMA.P_oeis_a153010

open OMA.S_oeis_a153010 PowerSeries

lemma inv_one_sub : ((1 : PowerSeries ℚ) - X)⁻¹ = PowerSeries.mk 1 := by
  symm
  rw [PowerSeries.eq_inv_iff_mul_eq_one (by simp)]
  ext n
  rcases n with _ | n
  · simp
  · rw [mul_sub, mul_one, map_sub, PowerSeries.coeff_succ_mul_X]
    simp

lemma coeff_G (n : ℕ) : coeff n (X * (1 + X) * ((1 : PowerSeries ℚ) - X)⁻¹) =
    if n = 0 then 0 else if n = 1 then 1 else 2 := by
  rw [inv_one_sub, show (X : PowerSeries ℚ) * (1 + X) * PowerSeries.mk 1
      = X * PowerSeries.mk 1 + X ^ 2 * PowerSeries.mk 1 by ring, map_add,
    PowerSeries.coeff_X_pow_mul', ← pow_one (X : PowerSeries ℚ), PowerSeries.coeff_X_pow_mul']
  rcases n with _ | _ | n <;> simp
  norm_num

lemma gf_zero : toothpickGF 0 = X * (1 + X) * ((1 : PowerSeries ℚ) - X)⁻¹ := by
  simp [toothpickGF]

lemma gf_succ (K : ℕ) : toothpickGF (K + 1) = toothpickGF K *
    (1 + X ^ (2 ^ (K + 1) - 1) + 2 * X ^ (2 ^ (K + 1))) := by
  unfold toothpickGF
  rw [Finset.prod_Icc_succ_top (by omega)]
  ring

lemma coeff_step (A : PowerSeries ℚ) (N M n : ℕ) (_hM : M = N + 1) :
    coeff n (A * (1 + X ^ N + 2 * X ^ M)) = coeff n A +
      (if N ≤ n then coeff (n - N) A else 0) +
      2 * (if M ≤ n then coeff (n - M) A else 0) := by
  rw [show A * (1 + X ^ N + 2 * X ^ M) = A + A * X ^ N + PowerSeries.C (2 : ℚ) * (A * X ^ M) by
    rw [show (PowerSeries.C (2 : ℚ)) = 2 from map_ofNat _ 2]; ring]
  rw [map_add, map_add, PowerSeries.coeff_mul_X_pow', PowerSeries.coeff_C_mul,
    PowerSeries.coeff_mul_X_pow']

/-- coefficients of the truncated g.f. -/
noncomputable def c (K n : ℕ) : ℚ := coeff n (toothpickGF K)

lemma c_succ (K n : ℕ) : c (K + 1) n = c K n +
    (if 2 ^ (K + 1) - 1 ≤ n then c K (n - (2 ^ (K + 1) - 1)) else 0) +
    2 * (if 2 ^ (K + 1) ≤ n then c K (n - 2 ^ (K + 1)) else 0) := by
  unfold c
  rw [gf_succ, coeff_step _ (2 ^ (K + 1) - 1) (2 ^ (K + 1)) n
    (by have := Nat.one_le_two_pow (n := K + 1); omega)]

lemma c_zero (K : ℕ) : c K 0 = 0 := by
  unfold c toothpickGF
  rw [mul_assoc, mul_assoc, PowerSeries.coeff_zero_X_mul]

lemma c_base (n : ℕ) : c 0 n = if n = 0 then 0 else if n = 1 then 1 else 2 := by
  unfold c; rw [gf_zero, coeff_G]

lemma big (K : ℕ) : (∀ n, 2 ^ (K + 1) ≤ n → c K n = 2 * 4 ^ K) ∧
    c K (2 ^ (K + 1) - 1) = 2 * 4 ^ K - 2 ^ K := by
  induction K with
  | zero =>
    refine ⟨fun n hn => ?_, ?_⟩
    · rw [c_base]; simp at hn; rw [if_neg (by omega), if_neg (by omega)]; norm_num
    · rw [c_base]; norm_num
  | succ K ih =>
    obtain ⟨h1, h2⟩ := ih
    have hp : 2 ^ (K + 1 + 1) = 2 * 2 ^ (K + 1) := by ring
    have hpos : 2 ≤ 2 ^ (K + 1) := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ (K + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    refine ⟨fun n hn => ?_, ?_⟩
    · rw [c_succ, if_pos (by omega), if_pos (by omega), h1 n (by omega),
        h1 _ (by omega), h1 _ (by omega)]
      ring
    · rw [c_succ, if_pos (by omega), if_pos (by omega), h1 _ (by omega),
        show 2 ^ (K + 1 + 1) - 1 - (2 ^ (K + 1) - 1) = 2 ^ (K + 1) by omega, h1 _ le_rfl,
        show 2 ^ (K + 1 + 1) - 1 - 2 ^ (K + 1) = 2 ^ (K + 1) - 1 by omega, h2]
      ring

lemma stab1 (K n : ℕ) (h : n < 2 ^ (K + 1) - 1) : c (K + 1) n = c K n := by
  rw [c_succ, if_neg (by omega), if_neg (by omega)]; ring

lemma stab (K n : ℕ) (h : n < 2 ^ (K + 1) - 1) : ∀ M, K ≤ M → c M n = c K n := by
  intro M hM
  induction M, hM using Nat.le_induction with
  | base => rfl
  | succ M hKM ih =>
    rw [stab1 M n ?_, ih]
    have : 2 ^ (K + 1) ≤ 2 ^ (M + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega

lemma n_lt (n : ℕ) : n < 2 ^ (n + 1) - 1 := by
  have := Nat.lt_two_pow_self (n := n + 1); omega

lemma A_eq (K n : ℕ) (h : n < 2 ^ (K + 1) - 1) : A153006 n = c K n := by
  unfold A153006
  change c n n = c K n
  rw [← stab n n (n_lt n) (max K n) (le_max_right _ _), stab K n h (max K n) (le_max_left _ _)]

lemma A_top (K : ℕ) : A153006 (2 ^ (K + 1) - 1) = 2 * 4 ^ K - 2 ^ K := by
  have hpos : 1 ≤ 2 ^ (K + 1) := Nat.one_le_two_pow
  rw [A_eq (K + 1) _ (by have : 2 ^ (K + 1 + 1) = 2 * 2 ^ (K + 1) := by ring
                         omega), c_succ, if_pos le_rfl, Nat.sub_self, c_zero,
    if_neg (by omega), (big K).2]
  ring

lemma c_eq_A (K m : ℕ) (h : m ≤ 2 ^ (K + 1) - 1) : c K m = A153006 m := by
  rcases Nat.lt_or_ge m (2 ^ (K + 1) - 1) with h1 | h1
  · rw [A_eq K m h1]
  · rw [show m = 2 ^ (K + 1) - 1 by omega, A_top, (big K).2]

lemma A_rec (K j : ℕ) (hj : j ≤ 2 ^ (K + 1) - 2) :
    A153006 (2 ^ (K + 1) + j) = 2 * 4 ^ K + A153006 (j + 1) + 2 * A153006 j := by
  have hpos : 2 ≤ 2 ^ (K + 1) := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ (K + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hp : 2 ^ (K + 1 + 1) = 2 * 2 ^ (K + 1) := by ring
  rw [A_eq (K + 1) _ (by omega), c_succ, if_pos (by omega), if_pos (by omega),
    (big K).1 _ (by omega), show 2 ^ (K + 1) + j - (2 ^ (K + 1) - 1) = j + 1 by omega,
    show 2 ^ (K + 1) + j - 2 ^ (K + 1) = j by omega, c_eq_A K _ (by omega), c_eq_A K _ (by omega)]

lemma A_zero : A153006 0 = 0 := by
  rw [A_eq 0 0 (by norm_num), c_zero]

/-- The zero set. -/
def Z (n : ℕ) : Prop := n = 0 ∨ n = 2 ∨ ∃ K, n = 2 ^ (K + 1) - 1

lemma key (n : ℕ) : 0 ≤ A153007 n ∧ (A153007 n = 0 ↔ Z n) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [A153007, A_zero, Z]
  obtain ⟨L, hL1, hL2⟩ : ∃ L, 2 ^ L ≤ n + 1 ∧ n + 1 < 2 ^ (L + 1) :=
    ⟨Nat.log 2 (n + 1), Nat.pow_log_le_self 2 (by omega), Nat.lt_pow_succ_log_self (by norm_num) _⟩
  have hL0 : 1 ≤ L := by
    by_contra h0
    have : L = 0 := by omega
    rw [this] at hL2; omega
  obtain ⟨K, rfl⟩ : ∃ K, L = K + 1 := ⟨L - 1, by omega⟩
  have hp : 2 ^ (K + 1 + 1) = 2 * 2 ^ (K + 1) := by ring
  rcases Nat.lt_or_ge n (2 ^ (K + 1)) with h1 | h1
  · -- n = 2^(K+1) - 1
    have hn' : n = 2 ^ (K + 1) - 1 := by omega
    have hz : A153007 n = 0 := by
      unfold A153007
      rw [hn', A_top]
      have hc : ((2 ^ (K + 1) - 1 : ℕ) : ℚ) = 2 * 2 ^ K - 1 := by
        rw [Nat.cast_sub Nat.one_le_two_pow]; push_cast; ring
      rw [hc, show (4 : ℚ) ^ K = 2 ^ K * 2 ^ K by rw [← mul_pow]; norm_num]; ring
    exact ⟨hz.ge, by simp only [hz, true_iff]; exact Or.inr (Or.inr ⟨K, hn'⟩)⟩
  · obtain ⟨j, rfl⟩ : ∃ j, n = 2 ^ (K + 1) + j := ⟨n - 2 ^ (K + 1), by omega⟩
    have hj : j ≤ 2 ^ (K + 1) - 2 := by omega
    have hpos : 2 ≤ 2 ^ (K + 1) := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ (K + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    obtain ⟨d1, -⟩ := ih (j + 1) (by omega)
    obtain ⟨d0, h0⟩ := ih j (by omega)
    have hD : A153007 (2 ^ (K + 1) + j) = ((2 : ℚ) ^ (K + 1) * j + 2 ^ K - (j + 1) ^ 2)
        + A153007 (j + 1) + 2 * A153007 j := by
      unfold A153007
      rw [A_rec K j hj, show (4 : ℚ) ^ K = 2 ^ K * 2 ^ K by rw [← mul_pow]; norm_num]
      push_cast; ring
    have hjq : (j : ℚ) ≤ 2 ^ (K + 1) - 2 := by
      have : ((j : ℕ) : ℚ) ≤ ((2 ^ (K + 1) - 2 : ℕ) : ℚ) := by exact_mod_cast hj
      rw [Nat.cast_sub hpos] at this; push_cast at this; exact this
    have hg : (2 : ℚ) ^ K - 1 ≤ (2 : ℚ) ^ (K + 1) * j + 2 ^ K - (j + 1) ^ 2 := by
      have hj0 : (0 : ℚ) ≤ j := Nat.cast_nonneg j
      have : (0 : ℚ) ≤ j * (2 ^ (K + 1) - 2 - j) := mul_nonneg hj0 (by linarith)
      nlinarith
    have hK1 : (1 : ℚ) ≤ 2 ^ K := one_le_pow₀ (by norm_num)
    rcases Nat.eq_zero_or_pos K with rfl | hK
    · -- n = 2 + j with j = 0
      have hj0 : j = 0 := by simp at hj; omega
      subst hj0
      have hz1 : A153007 1 = 0 := (ih 1 (by norm_num)).2.2 (Or.inr (Or.inr ⟨0, by norm_num⟩))
      have hz0 : A153007 0 = 0 := (ih 0 (by norm_num)).2.2 (Or.inl rfl)
      have hz : A153007 (2 ^ (0 + 1) + 0) = 0 := by rw [hD, hz1, hz0]; norm_num
      exact ⟨hz.ge, by simp only [hz, true_iff]; exact Or.inr (Or.inl (by norm_num))⟩
    · have hK2 : (2 : ℚ) ≤ 2 ^ K := by
        calc (2 : ℚ) = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ K := pow_le_pow_right₀ (by norm_num) hK
      have hpos' : 0 < A153007 (2 ^ (K + 1) + j) := by rw [hD]; linarith
      refine ⟨hpos'.le, ⟨fun h => absurd h hpos'.ne', fun hZ => ?_⟩⟩
      exfalso
      have h4 : 4 ≤ 2 ^ (K + 1) := by
        calc 4 = 2 ^ 2 := by norm_num
          _ ≤ 2 ^ (K + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
      rcases hZ with h | h | ⟨M, hM⟩
      · omega
      · omega
      · rcases Nat.lt_or_ge M (K + 1) with hMK | hMK
        · have : 2 ^ (M + 1) ≤ 2 ^ (K + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
          omega
        · have : 2 ^ (K + 1 + 1) ≤ 2 ^ (M + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
          omega

/-- The explicit enumeration of the zero set. -/
def f : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | 2 => 2
  | n + 3 => 2 ^ (n + 2) - 1

lemma f_mono : StrictMono f := by
  apply strictMono_nat_of_lt_succ
  intro n
  rcases n with _ | _ | _ | n
  · simp [f]
  · simp [f]
  · simp [f]
  · simp only [f]
    have : 2 ^ (n + 1 + 2) = 2 * 2 ^ (n + 2) := by ring
    have : 1 ≤ 2 ^ (n + 2) := Nat.one_le_two_pow
    omega

lemma Z_iff (n : ℕ) : Z n ↔ n ∈ Set.range f := by
  constructor
  · rintro (rfl | rfl | ⟨K, rfl⟩)
    · exact ⟨0, rfl⟩
    · exact ⟨2, rfl⟩
    · rcases K with _ | m
      · exact ⟨1, rfl⟩
      · exact ⟨m + 3, rfl⟩
  · rintro ⟨i, rfl⟩
    rcases i with _ | _ | _ | m
    · exact Or.inl rfl
    · exact Or.inr (Or.inr ⟨0, rfl⟩)
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr ⟨m + 1, rfl⟩)

lemma a_eq (n : ℕ) : a n = f n := by
  have hp : ∀ m, (A153007 m = 0) ↔ m ∈ Set.range f := fun m => (key m).2.trans (Z_iff m)
  have hall : ∀ i, A153007 (f i) = 0 := fun i => (hp _).2 ⟨i, rfl⟩
  have hinf : (Set.ofPred (fun m => A153007 m = 0)).Infinite :=
    Set.infinite_of_injective_forall_mem f_mono.injective (fun i => hall i)
  have := Nat.nth_comp_of_strictMono (p := fun m => A153007 m = 0) (n := n) f_mono
    (fun k hk => (hp k).1 hk) (fun hfi => absurd hfi hinf)
  rw [Nat.nth_of_forall (fun n' _ => hall n')] at this
  unfold a; rw [← this]

end OMA.P_oeis_a153010

open OMA.S_oeis_a153010 OMA.P_oeis_a153010 PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a153010.main := by
  refine ⟨?_, ?_, ?_⟩
  · have e1 : PowerSeries.mk (fun n => (a n : ℚ)) * ((1 - X) * (1 - 2 * X)) =
        PowerSeries.mk (fun n => (a n : ℚ)) - PowerSeries.C (3 : ℚ) * (PowerSeries.mk
          (fun n => (a n : ℚ)) * X ^ 1) + PowerSeries.C (2 : ℚ) * (PowerSeries.mk
          (fun n => (a n : ℚ)) * X ^ 2) := by
      rw [show (PowerSeries.C (3 : ℚ)) = 3 from map_ofNat _ 3,
        show (PowerSeries.C (2 : ℚ)) = 2 from map_ofNat _ 2]; ring
    have e2 : (X : PowerSeries ℚ) * (1 - X - X ^ 2 + 2 * X ^ 3) =
        X ^ 1 - X ^ 2 - X ^ 3 + (X ^ 4 + X ^ 4) := by
      ring
    rw [e1, e2]
    ext n
    simp only [map_add, map_sub, PowerSeries.coeff_C_mul, PowerSeries.coeff_mul_X_pow',
      PowerSeries.coeff_X_pow, PowerSeries.coeff_mk]
    rcases n with _ | _ | _ | _ | _ | n
    · simp [a_eq, f]
    · simp [a_eq, f]
    · simp [a_eq, f]; norm_num
    · simp [a_eq, f]; norm_num
    · simp [a_eq, f]; norm_num
    · simp only [a_eq, f, show n + 5 - 1 = n + 1 + 3 by omega,
        show n + 5 - 2 = n + 3 by omega]
      simp only [show 1 ≤ n + 5 from by omega, show 2 ≤ n + 5 from by omega,
        show (n + 5 = 1) = False from by simp, show (n + 5 = 2) = False from by simp,
        show (n + 5 = 3) = False from by simp, show (n + 5 = 4) = False from by simp,
        if_true, if_false, show n + 5 - 1 = n + 1 + 3 by omega, show n + 5 - 2 = n + 3 by omega]
      rw [Nat.cast_sub Nat.one_le_two_pow, Nat.cast_sub Nat.one_le_two_pow,
        Nat.cast_sub Nat.one_le_two_pow]
      push_cast; ring
  · intro n hn
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 5 := ⟨n - 5, by omega⟩
    simp only [a_eq, show m + 5 - 1 = m + 1 + 3 by omega, show m + 5 - 2 = m + 3 by omega,
      show m + 5 = m + 2 + 3 by omega, f]
    rw [Nat.cast_sub Nat.one_le_two_pow, Nat.cast_sub Nat.one_le_two_pow,
      Nat.cast_sub Nat.one_le_two_pow]
    push_cast; ring
  · intro n hn
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
    rw [a_eq]; rfl

-- The statement statements/oeis-a153010.lean is now merged upstream; this proof was re-checked against it (tools/check.sh: accepted).

-- Re-checked against the statement and the proof now on main (tools/check.sh: accepted; tools/prooflen.py: shorter, 8162 against 8814).
