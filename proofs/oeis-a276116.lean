import OMAStatements.S_oeis_a276116

namespace OMA.Aux276116
open ArithmeticFunction

lemma inv_exists (n M : ℕ) (h : n.Coprime M) (hM : 1 ≤ M) : ∃ c, M ∣ n * c + 1 := by
  refine ⟨n ^ (Nat.totient M - 1) * (M - 1), ?_⟩
  have ht : 0 < Nat.totient M := Nat.totient_pos.mpr hM
  have h1 : n ^ Nat.totient M ≡ 1 [MOD M] := Nat.ModEq.pow_totient h
  have h2 : n * (n ^ (Nat.totient M - 1) * (M - 1)) = n ^ Nat.totient M * (M - 1) := by
    rw [← mul_assoc, ← pow_succ']; congr 2; omega
  rw [h2]
  have h3 : n ^ Nat.totient M * (M - 1) + 1 ≡ 1 * (M - 1) + 1 [MOD M] :=
    (h1.mul_right _).add_right 1
  rw [one_mul, Nat.sub_add_cancel hM] at h3
  exact Nat.modEq_zero_iff_dvd.mp (h3.trans (Nat.modEq_zero_iff_dvd.mpr dvd_rfl))

lemma lin_two {P a b x y : ℕ} (hP3 : 3 ≤ P) (hP : P.Prime) (ha : ¬ P ∣ a) (hxy : x < y)
    (hy : y ≤ 2) (h1 : P ∣ a * x + b) (h2 : P ∣ a * y + b) : False := by
  have h := Nat.dvd_sub h2 h1
  have e : a * y + b - (a * x + b) = a * (y - x) := by
    rw [Nat.mul_sub]; have := Nat.mul_le_mul_left a hxy.le; omega
  rw [e] at h
  rcases (Nat.Prime.dvd_mul hP).mp h with h | h
  · exact ha h
  · have := Nat.le_of_dvd (by omega) h; omega

lemma never {P a b : ℕ} (ha : P ∣ a) (hb : ¬ P ∣ b) (x : ℕ) : ¬ P ∣ a * x + b :=
  fun h => hb ((Nat.dvd_add_right (dvd_mul_of_dvd_left ha x)).mp h)

lemma lin_pick {P a b : ℕ} (ha : ¬ P ∣ a) (u : ℕ → ℕ) (hu : ∀ x, ¬ P ∣ u x) (hP : P.Prime) :
    ∃ x, ¬ P ∣ u x * (a * x + b) := by
  by_cases h0 : P ∣ a * 0 + b
  · refine ⟨1, fun h => ?_⟩
    rcases (Nat.Prime.dvd_mul hP).mp h with h | h
    · exact hu 1 h
    · have : P ∣ a * 1 + b - (a * 0 + b) := Nat.dvd_sub h h0
      simp at this; exact ha this
  · refine ⟨0, fun h => ?_⟩
    rcases (Nat.Prime.dvd_mul hP).mp h with h | h
    · exact hu 0 h
    · exact h0 h

lemma admissible (P M n c d : ℕ) (hP : P.Prime) (hd : M * d = n * c + 1) (hMn : n.Coprime M)
    (h2 : 2 ∣ M ∨ 2 ∣ n) : ∃ x, ¬ P ∣ (M * x + c) * (n * x + d) := by
  have hone : ¬ P ∣ 1 := fun h => hP.one_lt.ne' (Nat.dvd_one.mp h)
  have hc : P ∣ M → ¬ P ∣ c := fun h1 h2' => by
    have h3 : P ∣ n * c + 1 := hd ▸ dvd_mul_of_dvd_left h1 d
    exact hone ((Nat.dvd_add_right (dvd_mul_of_dvd_right h2' n)).mp h3)
  have hdn : P ∣ n → ¬ P ∣ d := fun h1 h2' => by
    have h3 : P ∣ n * c + 1 := hd ▸ dvd_mul_of_dvd_right h2' M
    exact hone ((Nat.dvd_add_right (dvd_mul_of_dvd_left h1 c)).mp h3)
  have hMn' : P ∣ M → P ∣ n → False := fun a b => by
    have := Nat.dvd_gcd b a
    rw [Nat.Coprime.gcd_eq_one hMn] at this
    exact hone this
  by_cases hPM : P ∣ M
  · have hPn : ¬ P ∣ n := fun h => hMn' hPM h
    obtain ⟨x, hx⟩ := lin_pick (b := d) hPn (fun x => M * x + c) (never hPM (hc hPM)) hP
    exact ⟨x, hx⟩
  · by_cases hPn : P ∣ n
    · obtain ⟨x, hx⟩ := lin_pick (b := c) hPM (fun x => n * x + d) (never hPn (hdn hPn)) hP
      exact ⟨x, by rw [mul_comm]; exact hx⟩
    · have hP3 : 3 ≤ P := by
        have := hP.two_le
        by_contra hlt
        have hP2 : P = 2 := by omega
        subst hP2
        rcases h2 with h | h
        · exact hPM h
        · exact hPn h
      by_contra hall
      push Not at hall
      have g := fun x => (Nat.Prime.dvd_mul hP).mp (hall x)
      rcases g 0 with a0 | b0 <;> rcases g 1 with a1 | b1 <;> rcases g 2 with a2 | b2
      · exact lin_two hP3 hP hPM (by norm_num : (0:ℕ) < 1) (by norm_num) a0 a1
      · exact lin_two hP3 hP hPM (by norm_num : (0:ℕ) < 1) (by norm_num) a0 a1
      · exact lin_two hP3 hP hPM (by norm_num : (0:ℕ) < 2) (by norm_num) a0 a2
      · exact lin_two hP3 hP hPn (by norm_num : (1:ℕ) < 2) (by norm_num) b1 b2
      · exact lin_two hP3 hP hPM (by norm_num : (1:ℕ) < 2) (by norm_num) a1 a2
      · exact lin_two hP3 hP hPn (by norm_num : (0:ℕ) < 2) (by norm_num) b0 b2
      · exact lin_two hP3 hP hPn (by norm_num : (0:ℕ) < 1) (by norm_num) b0 b1
      · exact lin_two hP3 hP hPn (by norm_num : (0:ℕ) < 1) (by norm_num) b0 b1

lemma core (hD : OMA.S_oeis_a276116.Dickson) (n ℓ : ℕ) (hn : 2 ≤ n) (hℓ : ℓ.Prime)
    (hℓn : ¬ ℓ ∣ n) (h2 : 2 ∣ ℓ ^ cardFactors n ∨ 2 ∣ n) :
    ∃ k : ℕ, 1 ≤ k ∧ cardFactors (k * n) = cardFactors (k * n + 1) := by
  set M := ℓ ^ cardFactors n with hMdef
  have hMn : n.Coprime M :=
    Nat.Coprime.pow_right _ (Nat.coprime_comm.mp ((Nat.Prime.coprime_iff_not_dvd hℓ).mpr hℓn))
  have hM0 : 0 < M := pow_pos hℓ.pos _
  obtain ⟨c, d, hd⟩ := inv_exists n M hMn hM0
  have hadm : ∀ P : ℕ, P.Prime → ∃ x : ℕ, ¬ P ∣ ∏ i : Fin 2, (![M, n] i * x + ![c, d] i) := by
    intro P hP
    simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    exact admissible P M n c d hP hd.symm hMn h2
  have hpos : ∀ i : Fin 2, 0 < ![M, n] i := by
    intro i; fin_cases i
    · simpa using hM0
    · simp; omega
  have hinf := hD 2 ![M, n] ![c, d] hpos hadm
  obtain ⟨x, hx⟩ := hinf.nonempty
  have hp : (M * x + c).Prime := by simpa using hx 0
  have hq : (n * x + d).Prime := by simpa using hx 1
  refine ⟨M * x + c, hp.one_lt.le, ?_⟩
  have e : (M * x + c) * n + 1 = M * (n * x + d) := by
    rw [mul_add M, ← hd]; ring
  rw [e, cardFactors_mul hp.ne_zero (by omega), cardFactors_mul hM0.ne' hq.ne_zero,
    cardFactors_apply_prime hp, cardFactors_apply_prime hq, hMdef, cardFactors_apply_prime_pow hℓ]
  ring

end OMA.Aux276116

open OMA.S_oeis_a276116 in
theorem OMA.solution : type_of% @OMA.S_oeis_a276116.main := by
  intro hD n hn
  rcases Nat.lt_or_ge n 2 with h1 | h2
  · have : n = 1 := by omega
    subst this
    refine ⟨2, by norm_num, ?_⟩
    rw [show 2 * 1 = 2 by norm_num, show 2 * 1 + 1 = 3 by norm_num,
      ArithmeticFunction.cardFactors_apply_prime Nat.prime_two,
      ArithmeticFunction.cardFactors_apply_prime Nat.prime_three]
  · rcases Nat.even_or_odd n with he | ho
    · have hp : (Nat.minFac (n + 1)).Prime := Nat.minFac_prime (by omega)
      refine OMA.Aux276116.core hD n _ h2 hp ?_ (Or.inr (even_iff_two_dvd.mp he))
      intro h
      have h3 : Nat.minFac (n + 1) ∣ n + 1 := Nat.minFac_dvd _
      have : Nat.minFac (n + 1) ∣ 1 := (Nat.dvd_add_right h).mp h3
      exact hp.one_lt.ne' (Nat.dvd_one.mp this)
    · have hr : 0 < ArithmeticFunction.cardFactors n :=
        ArithmeticFunction.cardFactors_pos_iff_one_lt.mpr (by omega)
      refine OMA.Aux276116.core hD n 2 h2 Nat.prime_two ?_ (Or.inl (dvd_pow_self 2 hr.ne'))
      exact fun h => (Nat.not_even_iff_odd.mpr ho) (even_iff_two_dvd.mpr h)
