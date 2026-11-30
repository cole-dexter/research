import OMAStatements.S_mo_378147

namespace OMA.Aux_mo_378147

def L : List (ℕ × ℕ) :=
  [(0, 99577), (1, 4), (1, 922), (1, 3688), (9, 12446), (39, 317), (97, 3316), (913, 16444)]

def chk1 : Bool := (List.range 977).all fun j => (List.range (1952 / (2 * j + 1) + 1)).all fun e =>
  (99577 - j) % e != 0 || (99577 - j) / e ≤ 1 || (99577 - j) / e % (2 * j + 1) != 1 % (2 * j + 1) ||
    L.contains (j, (99577 - j) / e)

def chk2 : Bool := (List.range 51).all fun s => (List.range 316).all fun e =>
  s == 0 || e == 0 || decide (99577 < e * (s + 1)) || (99577 - e * (s + 1)) % (2 * e * s + 1) != 0 ||
    L.contains ((99577 - e * (s + 1)) / (2 * e * s + 1),
      (2 * ((99577 - e * (s + 1)) / (2 * e * s + 1)) + 1) * s + 1)

def chk3 : Bool := (List.range 158).all fun j => (List.range 51).all fun s =>
  s == 0 || (99577 - j) % ((2 * j + 1) * s + 1) != 0 || L.contains (j, (2 * j + 1) * s + 1)

theorem h1 : chk1 = true := by decide +kernel
theorem h2 : chk2 = true := by decide +kernel
theorem h3 : chk3 = true := by decide +kernel

theorem key (j d : ℕ) (hj : j < 99577) (hd : d ∣ 99577 - j) (hd1 : 1 < d)
    (hm : d ≡ 1 [MOD 2 * j + 1]) : (j, d) ∈ L := by
  obtain ⟨e, he⟩ := hd
  have hm' : (2 * j + 1) ∣ d - 1 := (Nat.modEq_iff_dvd' hd1.le).mp hm.symm
  obtain ⟨s, hs⟩ := hm'
  have hd' : d = (2 * j + 1) * s + 1 := by omega
  have hs1 : 1 ≤ s := by
    rcases Nat.eq_zero_or_pos s with h | h
    · subst h; omega
    · exact h
  have he1 : 1 ≤ e := by
    rcases Nat.eq_zero_or_pos e with h | h
    · subst h; omega
    · exact h
  have h0 : 99577 = d * e + j := (Nat.sub_eq_iff_eq_add hj.le).mp he
  have hde : (2 * j + 1) * e ≤ 99577 := by
    rw [h0, hd']; nlinarith
  by_cases hs51 : 51 ≤ s
  · have hb : (2 * j + 1) * e ≤ 1952 := by rw [hd'] at h0; nlinarith
    have hj977 : j < 977 := by nlinarith
    have he2 : e < 1952 / (2 * j + 1) + 1 := by
      rw [Nat.lt_succ_iff, Nat.le_div_iff_mul_le (by omega)]; linarith [mul_comm e (2 * j + 1)]
    have hc := h1
    simp only [chk1, List.all_eq_true, List.mem_range] at hc
    have hc' := hc j hj977 e he2
    have hmod : (99577 - j) % e = 0 := by rw [he]; exact Nat.mul_mod_left d e
    have hdiv : (99577 - j) / e = d := by rw [he]; exact Nat.mul_div_cancel d he1
    rw [hmod, hdiv] at hc'
    have : d % (2 * j + 1) = 1 % (2 * j + 1) := hm
    simp [this, show ¬ d ≤ 1 by omega] at hc'
    exact hc'
  · by_cases he316 : e ≤ 315
    · have hr : 99577 - e * (s + 1) = j * (2 * e * s + 1) := by
        have : 99577 = j * (2 * e * s + 1) + e * (s + 1) := by rw [h0, hd']; ring
        omega
      have hle : ¬ 99577 < e * (s + 1) := by
        have : 99577 = j * (2 * e * s + 1) + e * (s + 1) := by rw [h0, hd']; ring
        omega
      have hc := h2
      simp only [chk2, List.all_eq_true, List.mem_range] at hc
      have hc' := hc s (by omega) e (by omega)
      rw [hr, Nat.mul_mod_left, Nat.mul_div_cancel j (by omega)] at hc'
      simp [hle, show s ≠ 0 by omega, show e ≠ 0 by omega] at hc'
      rw [hd']; exact hc'
    · have hj158 : j < 158 := by
        by_contra hcon
        have : 316 * 316 ≤ (2 * j + 1) * e := Nat.mul_le_mul (by omega) (by omega)
        omega
      have hc := h3
      simp only [chk3, List.all_eq_true, List.mem_range] at hc
      have hc' := hc j hj158 s (by omega)
      have hmod : (99577 - j) % ((2 * j + 1) * s + 1) = 0 := by
        rw [he, hd']; exact Nat.mul_mod_right _ e
      rw [hmod] at hc'
      simp [show s ≠ 0 by omega] at hc'
      rw [hd']; exact hc'

theorem sum_le (n : ℕ) (hk : ∀ j d, j < n → d ∣ n - j → 1 < d → d ≡ 1 [MOD 2 * j + 1] → (j, d) ∈ L) :
    ∑ j ∈ Finset.range n, OMA.S_mo_378147.D (2 * j + 1) (n - j) ≤ L.toFinset.card := by
  unfold OMA.S_mo_378147.D
  rw [← Finset.card_sigma]
  apply Finset.card_le_card_of_injOn (fun x => (x.1, x.2))
  · intro x hx
    simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_range, Finset.mem_filter,
      Nat.mem_divisors] at hx
    simp only [Finset.mem_coe, List.mem_toFinset]
    exact hk x.1 x.2 hx.1 hx.2.1.1 hx.2.2.1 hx.2.2.2
  · intro x _ y _ h
    simp only [Prod.mk.injEq] at h
    exact Sigma.ext h.1 (heq_of_eq h.2)

theorem card_L : L.toFinset.card = 8 := by decide

theorem a_le : OMA.S_mo_378147.a 99577 ≤ 9 := by
  have h := sum_le 99577 key
  rw [card_L] at h
  rw [OMA.S_mo_378147.a]
  exact le_trans (Nat.add_le_add_left h 1) (by norm_num)

theorem log_ge : (11 : ℤ) ≤ ⌊Real.log ((99577 : ℕ) : ℝ)⌋ := by
  have hexp : Real.exp 11 < 99577 := by
    have h := Real.exp_one_lt_d9
    have h11 : Real.exp 11 = Real.exp 1 ^ 11 := by
      rw [← Real.exp_nat_mul]; norm_num
    rw [h11]
    calc Real.exp 1 ^ 11 < (2.7182818286 : ℝ) ^ 11 :=
          pow_lt_pow_left₀ h (Real.exp_pos 1).le (by norm_num)
      _ < 99577 := by norm_num
  have hl : (11 : ℝ) ≤ Real.log ((99577 : ℕ) : ℝ) := by
    rw [← Real.log_exp 11]
    exact Real.log_le_log (Real.exp_pos 11) (by push_cast; linarith)
  exact Int.le_floor.mpr (by exact_mod_cast hl)

end OMA.Aux_mo_378147

open OMA.S_mo_378147 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_378147.main) := by
  intro h
  have h2 := h.2 99577 (by norm_num)
  have ha := OMA.Aux_mo_378147.a_le
  have hf := OMA.Aux_mo_378147.log_ge
  have : ((a 99577 : ℕ) : ℤ) ≤ 9 := by exact_mod_cast ha
  generalize ((a 99577 : ℕ) : ℤ) = A at h2 this
  generalize ⌊Real.log ((99577 : ℕ) : ℝ)⌋ = F at h2 hf
  omega
