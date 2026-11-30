import OMAReductions.R_Erdos67_erdos_67_variants_complex_R1_H2_R1_H1_R1_H3_R1
import Mathlib

/-! Chebyshev-type bounds for the reciprocal sum of the primes in [δH/2, δH]. -/

open Finset ArithmeticFunction

namespace OMA.E67

lemma log_fact_sum (n : ℕ) :
    Real.log (n.factorial : ℝ) = ∑ k ∈ Ioc 0 n, Real.log (k : ℝ) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_Ioc_succ_top (Nat.zero_le k), ← ih, Nat.factorial_succ]
    push_cast
    rw [Real.log_mul (by positivity) (by positivity)]
    ring

lemma log_fact_vm {m n : ℕ} (hmn : m ≤ n) :
    Real.log (m.factorial : ℝ) = ∑ d ∈ Ioc 0 n, vonMangoldt d * ((m / d : ℕ) : ℝ) := by
  rw [log_fact_sum]
  have h2 : ∀ k ∈ Ioc 0 m,
      Real.log (k : ℝ) = ∑ d ∈ Ioc 0 n, if d ∣ k then vonMangoldt d else 0 := by
    intro k hk
    obtain ⟨hk0, hkm⟩ := mem_Ioc.mp hk
    rw [← vonMangoldt_sum, ← Finset.sum_filter]
    apply Finset.sum_congr _ (fun _ _ => rfl)
    ext d
    simp only [Nat.mem_divisors, mem_filter, mem_Ioc]
    constructor
    · rintro ⟨hd, _⟩
      exact ⟨⟨Nat.pos_of_dvd_of_pos hd hk0, (Nat.le_of_dvd hk0 hd).trans (hkm.trans hmn)⟩, hd⟩
    · rintro ⟨_, hd⟩
      exact ⟨hd, hk0.ne'⟩
  rw [Finset.sum_congr rfl h2, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro d _
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, Nat.Ioc_filter_dvd_card_eq_div,
    mul_comm]

lemma psi_nat (m n : ℕ) (hmn : m ≤ n) :
    Chebyshev.psi (m : ℝ) = ∑ d ∈ Ioc 0 n, if d ≤ m then vonMangoldt d else 0 := by
  rw [Chebyshev.psi, Nat.floor_natCast, ← Finset.sum_filter]
  apply Finset.sum_congr _ (fun _ _ => rfl)
  ext d
  simp only [mem_filter, mem_Ioc]
  constructor
  · rintro ⟨h0, h1⟩
    exact ⟨⟨h0, h1.trans hmn⟩, h1⟩
  · rintro ⟨⟨h0, _⟩, h1⟩
    exact ⟨h0, h1⟩

lemma key1 (n : ℕ) :
    Real.log (n.factorial : ℝ) - 2 * Real.log ((n / 2).factorial : ℝ)
      - Real.log ((n / 3).factorial : ℝ) + 2 * Real.log ((n / 6).factorial : ℝ)
      ≤ Chebyshev.psi (n : ℝ) - Chebyshev.psi ((n / 2 : ℕ) : ℝ)
        + Chebyshev.psi ((n / 7 : ℕ) : ℝ) := by
  rw [log_fact_vm (le_refl n), log_fact_vm (Nat.div_le_self n 2),
    log_fact_vm (Nat.div_le_self n 3), log_fact_vm (Nat.div_le_self n 6), psi_nat n n le_rfl,
    psi_nat (n / 2) n (Nat.div_le_self n 2), psi_nat (n / 7) n (Nat.div_le_self n 7),
    Finset.mul_sum, Finset.mul_sum]
  simp only [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro d hd
  obtain ⟨hd0, hdn⟩ := mem_Ioc.mp hd
  rw [if_pos hdn]
  have hL : (0 : ℝ) ≤ vonMangoldt d := vonMangoldt_nonneg
  have e2 : n / 2 / d = n / d / 2 := by
    rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, mul_comm]
  have e3 : n / 3 / d = n / d / 3 := by
    rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, mul_comm]
  have e6 : n / 6 / d = n / d / 6 := by
    rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, mul_comm]
  rw [e2, e3, e6]
  have c1 : ∀ q : ℕ, q + 2 * (q / 6) ≤ 1 + 2 * (q / 2) + q / 3 := fun q => by omega
  have c0 : ∀ q : ℕ, 2 ≤ q → q ≤ 6 → q + 2 * (q / 6) ≤ 2 * (q / 2) + q / 3 :=
    fun q h1 h2 => by omega
  by_cases h7 : d ≤ n / 7
  · have h2 : d ≤ n / 2 := by omega
    rw [if_pos h7, if_pos h2]
    have hq := c1 (n / d)
    have hq' : ((n / d : ℕ) : ℝ) + 2 * ((n / d / 6 : ℕ) : ℝ) ≤
        1 + 2 * ((n / d / 2 : ℕ) : ℝ) + ((n / d / 3 : ℕ) : ℝ) := by exact_mod_cast hq
    nlinarith [mul_le_mul_of_nonneg_left hq' hL]
  · rw [if_neg h7]
    by_cases h2 : d ≤ n / 2
    · rw [if_pos h2]
      have hq2 : 2 ≤ n / d := (Nat.le_div_iff_mul_le hd0).mpr (by omega)
      have hq6 : n / d < 7 := (Nat.div_lt_iff_lt_mul hd0).mpr (by omega)
      have hq := c0 (n / d) hq2 (by omega)
      have hq' : ((n / d : ℕ) : ℝ) + 2 * ((n / d / 6 : ℕ) : ℝ) ≤
          2 * ((n / d / 2 : ℕ) : ℝ) + ((n / d / 3 : ℕ) : ℝ) := by exact_mod_cast hq
      nlinarith [mul_le_mul_of_nonneg_left hq' hL]
    · rw [if_neg h2]
      have h1 : n / d = 1 := Nat.div_eq_of_lt_le (by omega) (by omega)
      rw [h1]
      norm_num

lemma key2 (n : ℕ) :
    Chebyshev.psi (n : ℝ) - Chebyshev.psi ((n / 2 : ℕ) : ℝ) ≤
      Real.log (n.factorial : ℝ) - 2 * Real.log ((n / 2).factorial : ℝ) := by
  rw [log_fact_vm (le_refl n), log_fact_vm (Nat.div_le_self n 2), psi_nat n n le_rfl,
    psi_nat (n / 2) n (Nat.div_le_self n 2), Finset.mul_sum, ← Finset.sum_sub_distrib,
    ← Finset.sum_sub_distrib]
  apply Finset.sum_le_sum
  intro d hd
  obtain ⟨hd0, hdn⟩ := mem_Ioc.mp hd
  rw [if_pos hdn]
  have hL : (0 : ℝ) ≤ vonMangoldt d := vonMangoldt_nonneg
  have e2 : n / 2 / d = n / d / 2 := by
    rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, mul_comm]
  rw [e2]
  by_cases h : d ≤ n / 2
  · rw [if_pos h]
    have hq : 2 * (n / d / 2) ≤ n / d := by omega
    have hq' : 2 * ((n / d / 2 : ℕ) : ℝ) ≤ ((n / d : ℕ) : ℝ) := by exact_mod_cast hq
    nlinarith [mul_le_mul_of_nonneg_left hq' hL]
  · rw [if_neg h]
    have h1 : n / d = 1 := Nat.div_eq_of_lt_le (by omega) (by omega)
    rw [h1]
    norm_num

lemma key3 (n : ℕ) :
    Real.log (n.factorial : ℝ) - 2 * Real.log ((n / 2).factorial : ℝ) ≤
      n * Real.log 2 + Real.log ((n : ℝ) + 1) := by
  have hnat : n.factorial ≤ 2 ^ n * (n + 1) * ((n / 2).factorial * (n / 2).factorial) := by
    have h1 := Nat.choose_mul_factorial_mul_factorial (Nat.div_le_self n 2)
    have h2 : (n - n / 2).factorial ≤ (n + 1) * (n / 2).factorial := by
      have h3 : n - n / 2 = n / 2 ∨ n - n / 2 = n / 2 + 1 := by omega
      rcases h3 with h3 | h3
      · rw [h3]
        exact Nat.le_mul_of_pos_left _ (by omega)
      · rw [h3, Nat.factorial_succ]
        exact Nat.mul_le_mul_right _ (by omega)
    calc n.factorial = n.choose (n / 2) * (n / 2).factorial * (n - n / 2).factorial := h1.symm
      _ ≤ 2 ^ n * (n / 2).factorial * ((n + 1) * (n / 2).factorial) :=
          Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.choose_le_two_pow n (n / 2))) h2
      _ = _ := by ring
  have hreal : (n.factorial : ℝ) ≤
      2 ^ n * ((n : ℝ) + 1) * (((n / 2).factorial : ℝ) * ((n / 2).factorial : ℝ)) := by
    exact_mod_cast hnat
  have hpos : (0 : ℝ) < (n.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos n
  have hm : (0 : ℝ) < ((n / 2).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos (n / 2)
  have h := Real.log_le_log hpos hreal
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_mul hm.ne' hm.ne', Real.log_pow] at h
  linarith

lemma fact_lower (n : ℕ) : (n : ℝ) * Real.log n - n ≤ Real.log (n.factorial : ℝ) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Nat.factorial_succ]
    push_cast
    rw [Real.log_mul (by positivity) (by positivity)]
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · norm_num
    · have hk' : (0 : ℝ) < k := by exact_mod_cast hk
      have h1 : Real.log (((k : ℝ) + 1) / k) ≤ ((k : ℝ) + 1) / k - 1 :=
        Real.log_le_sub_one_of_pos (by positivity)
      rw [Real.log_div (by positivity) hk'.ne'] at h1
      have h2 : ((k : ℝ) + 1) / k - 1 = 1 / k := by
        rw [add_div, div_self hk'.ne']
        ring
      rw [h2] at h1
      have h3 : (k : ℝ) * (Real.log ((k : ℝ) + 1) - Real.log k) ≤ 1 := by
        have h4 := mul_le_mul_of_nonneg_left h1 hk'.le
        rwa [mul_one_div_cancel hk'.ne'] at h4
      nlinarith [ih, h3]

lemma fact_upper (n : ℕ) :
    Real.log (n.factorial : ℝ) ≤ ((n : ℝ) + 1) * Real.log ((n : ℝ) + 1) - n := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Nat.factorial_succ]
    push_cast
    rw [Real.log_mul (by positivity) (by positivity)]
    have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hk2 : (0 : ℝ) < (k : ℝ) + 2 := by positivity
    have h1 : 1 - (((k : ℝ) + 2) / ((k : ℝ) + 1))⁻¹ ≤ Real.log (((k : ℝ) + 2) / ((k : ℝ) + 1)) :=
      Real.one_sub_inv_le_log_of_pos (by positivity)
    rw [Real.log_div hk2.ne' hk1.ne', inv_div, one_sub_div hk2.ne'] at h1
    have h2 : ((k : ℝ) + 2 - ((k : ℝ) + 1)) / ((k : ℝ) + 2) = 1 / ((k : ℝ) + 2) := by
      congr 1
      ring
    rw [h2] at h1
    have h3 : 1 ≤ ((k : ℝ) + 2) * (Real.log ((k : ℝ) + 2) - Real.log ((k : ℝ) + 1)) := by
      have h4 := mul_le_mul_of_nonneg_left h1 hk2.le
      rwa [mul_one_div_cancel hk2.ne'] at h4
    have e : (k : ℝ) + 1 + 1 = (k : ℝ) + 2 := by ring
    rw [e]
    nlinarith [ih, h3]

lemma fact_div_upper (n k : ℕ) (hk : 0 < k) (hk6 : k ≤ 6) :
    Real.log ((n / k).factorial : ℝ) ≤
      ((n : ℝ) + k) / k * (Real.log ((n : ℝ) + 6) - Real.log k) - ((n / k : ℕ) : ℝ) := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hk6' : (k : ℝ) ≤ 6 := by exact_mod_cast hk6
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have h0 := fact_upper (n / k)
  have ha : ((n / k : ℕ) : ℝ) ≤ (n : ℝ) / k := by
    rw [le_div_iff₀ hk']
    exact_mod_cast Nat.div_mul_le_self n k
  have ha0 : (0 : ℝ) ≤ ((n / k : ℕ) : ℝ) := Nat.cast_nonneg _
  have h1 : ((n / k : ℕ) : ℝ) + 1 ≤ ((n : ℝ) + k) / k := by
    rw [add_div, div_self hk'.ne']
    linarith
  have h2 : Real.log (((n / k : ℕ) : ℝ) + 1) ≤ Real.log ((n : ℝ) + 6) - Real.log k := by
    rw [← Real.log_div (by positivity) hk'.ne']
    apply Real.log_le_log (by positivity)
    calc ((n / k : ℕ) : ℝ) + 1 ≤ ((n : ℝ) + k) / k := h1
      _ ≤ ((n : ℝ) + 6) / k := by gcongr
  have h3 : (0 : ℝ) ≤ Real.log (((n / k : ℕ) : ℝ) + 1) := Real.log_nonneg (by linarith)
  have h4 : (((n / k : ℕ) : ℝ) + 1) * Real.log (((n / k : ℕ) : ℝ) + 1) ≤
      ((n : ℝ) + k) / k * (Real.log ((n : ℝ) + 6) - Real.log k) :=
    mul_le_mul h1 h2 h3 (by positivity)
  linarith

lemma fact_six_lower (n : ℕ) (hn : 6 ≤ n) :
    (n : ℝ) / 6 * (Real.log n - Real.log 6) - Real.log n - 1 - (n : ℝ) / 6 ≤
      Real.log ((n / 6).factorial : ℝ) := by
  have hc1 : 1 ≤ n / 6 := by omega
  have hc : (1 : ℝ) ≤ ((n / 6 : ℕ) : ℝ) := by exact_mod_cast hc1
  have hn' : (6 : ℝ) ≤ n := by exact_mod_cast hn
  have hle : ((n / 6 : ℕ) : ℝ) ≤ (n : ℝ) / 6 := by
    rw [le_div_iff₀ (by norm_num)]
    exact_mod_cast Nat.div_mul_le_self n 6
  have hge : (n : ℝ) ≤ 6 * ((n / 6 : ℕ) : ℝ) + 5 := by
    have h : n ≤ 6 * (n / 6) + 5 := by omega
    exact_mod_cast h
  have h0 := fact_lower (n / 6)
  obtain ⟨c, hcdef⟩ : ∃ c : ℝ, c = ((n / 6 : ℕ) : ℝ) := ⟨_, rfl⟩
  rw [← hcdef] at hc hle hge h0
  have hcpos : 0 < c := by linarith
  have hnpos : (0 : ℝ) < n := by linarith
  have h1 : 1 - (6 * c / n)⁻¹ ≤ Real.log (6 * c / n) :=
    Real.one_sub_inv_le_log_of_pos (by positivity)
  rw [Real.log_div (by positivity) hnpos.ne', Real.log_mul (by norm_num) hcpos.ne', inv_div]
    at h1
  have h2 : c * ((n : ℝ) / (6 * c)) = n / 6 := by field_simp
  have h3 := mul_le_mul_of_nonneg_left h1 hcpos.le
  rw [mul_sub, mul_one, h2] at h3
  have hlog : 0 ≤ Real.log n - Real.log 6 := by
    rw [sub_nonneg]
    exact Real.log_le_log (by norm_num) hn'
  have l6 : 0 ≤ Real.log 6 := Real.log_nonneg (by norm_num)
  have hlogn : 0 ≤ Real.log n := Real.log_nonneg (by linarith)
  have h4 : ((n : ℝ) / 6 - c) * (Real.log n - Real.log 6) ≤
      5 / 6 * (Real.log n - Real.log 6) :=
    mul_le_mul_of_nonneg_right (by linarith) hlog
  nlinarith [h3, h4, h0]

lemma key4 (n : ℕ) (hn : 6 ≤ n) :
    2 / 3 * Real.log 2 * n - 5 * Real.log ((n : ℝ) + 6) - 12 ≤
    Real.log (n.factorial : ℝ) - 2 * Real.log ((n / 2).factorial : ℝ)
      - Real.log ((n / 3).factorial : ℝ) + 2 * Real.log ((n / 6).factorial : ℝ) := by
  have h2 := fact_div_upper n 2 (by norm_num) (by norm_num)
  have h3 := fact_div_upper n 3 (by norm_num) (by norm_num)
  have h6 := fact_six_lower n hn
  have hN := fact_lower n
  have ha : (n : ℝ) ≤ 2 * ((n / 2 : ℕ) : ℝ) + 1 := by
    have h : n ≤ 2 * (n / 2) + 1 := by omega
    exact_mod_cast h
  have hb : (n : ℝ) ≤ 3 * ((n / 3 : ℕ) : ℝ) + 2 := by
    have h : n ≤ 3 * (n / 3) + 2 := by omega
    exact_mod_cast h
  have hn' : (6 : ℝ) ≤ n := by exact_mod_cast hn
  have hnpos : (0 : ℝ) < n := by linarith
  have hl : (n : ℝ) * (Real.log ((n : ℝ) + 6) - Real.log n) ≤ 6 := by
    have h1 : Real.log (((n : ℝ) + 6) / n) ≤ ((n : ℝ) + 6) / n - 1 :=
      Real.log_le_sub_one_of_pos (by positivity)
    rw [Real.log_div (by positivity) hnpos.ne'] at h1
    have h2 : ((n : ℝ) + 6) / n - 1 = 6 / n := by
      rw [add_div, div_self hnpos.ne']
      ring
    rw [h2] at h1
    have h4 := mul_le_mul_of_nonneg_left h1 hnpos.le
    have h5 : (n : ℝ) * (6 / n) = 6 := by field_simp
    rwa [h5] at h4
  have hLN : Real.log n ≤ Real.log ((n : ℝ) + 6) := Real.log_le_log hnpos (by linarith)
  have hLN0 : 0 ≤ Real.log n := Real.log_nonneg (by linarith)
  have l6 : Real.log 6 = Real.log 2 + Real.log 3 := by
    rw [← Real.log_mul (by norm_num) (by norm_num)]
    norm_num
  have l2p : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have l3p : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
  simp only [Nat.cast_ofNat] at h2 h3
  rw [l6] at h6
  nlinarith [h2, h3, h6, hN, ha, hb, hl, l2p, l3p, hLN, hLN0]

lemma err_bound (n : ℕ) (hn : (10 : ℝ) ^ 14 ≤ n) :
    5 * Real.log ((n : ℝ) + 6) + 12 + 4 * (Real.sqrt n * Real.log n) ≤ 0.01 * n := by
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t = Real.sqrt (Real.sqrt n) := ⟨_, rfl⟩
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have ht2 : t ^ 2 = Real.sqrt n := by
    rw [ht]
    exact Real.sq_sqrt (Real.sqrt_nonneg _)
  have ht4 : t ^ 4 = n := by
    calc t ^ 4 = (t ^ 2) ^ 2 := by ring
      _ = (Real.sqrt n) ^ 2 := by rw [ht2]
      _ = n := Real.sq_sqrt hn0
  have ht0 : 0 ≤ t := by
    rw [ht]
    exact Real.sqrt_nonneg _
  have ht1000 : 3000 ≤ t := by
    by_contra h
    have h := not_le.mp h
    have h1 : t ^ 4 < 3000 ^ 4 := pow_lt_pow_left₀ h ht0 (by norm_num)
    rw [ht4] at h1
    norm_num at h1 hn
    linarith
  have htpos : 0 < t := by linarith
  have hlogt : Real.log t ≤ t - 1 := Real.log_le_sub_one_of_pos htpos
  have hlogn : Real.log n = 4 * Real.log t := by
    rw [← ht4, Real.log_pow]
    norm_num
  have hnpos : (0 : ℝ) < n := lt_of_lt_of_le (by norm_num) hn
  have hlog6 : Real.log ((n : ℝ) + 6) ≤ Real.log n + 1 := by
    have h1 : Real.log (((n : ℝ) + 6) / n) ≤ ((n : ℝ) + 6) / n - 1 :=
      Real.log_le_sub_one_of_pos (by positivity)
    rw [Real.log_div (by positivity) hnpos.ne'] at h1
    have h2 : ((n : ℝ) + 6) / n - 1 ≤ 1 := by
      rw [add_div, div_self hnpos.ne']
      have h3 : (6 : ℝ) / n ≤ 1 := by
        rw [div_le_one hnpos]
        exact le_trans (by norm_num) hn
      linarith
    linarith
  have e1 : Real.sqrt n * Real.log n = t ^ 2 * (4 * Real.log t) := by
    rw [← ht2, hlogn]
  have a0 : t ^ 2 * Real.log t ≤ t ^ 2 * (t - 1) :=
    mul_le_mul_of_nonneg_left hlogt (sq_nonneg t)
  have a1 : 3000 * t ^ 3 ≤ t ^ 4 := by
    nlinarith [mul_le_mul_of_nonneg_right ht1000 (pow_nonneg ht0 3)]
  have a2 : 1000000 * t ≤ t ^ 3 := by
    nlinarith [mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 3000) ht1000 2) ht0]
  calc 5 * Real.log ((n : ℝ) + 6) + 12 + 4 * (Real.sqrt n * Real.log n)
      ≤ 5 * (4 * Real.log t + 1) + 12 + 4 * (t ^ 2 * (4 * Real.log t)) := by
        rw [e1]
        linarith
    _ ≤ 0.01 * t ^ 4 := by nlinarith [a0, a1, a2, hlogt]
    _ = 0.01 * n := by rw [ht4]

lemma theta_nat (n : ℕ) :
    Chebyshev.theta (n : ℝ) = ∑ p ∈ Ioc 0 n, if p.Prime then Real.log p else 0 := by
  rw [Chebyshev.theta, Nat.floor_natCast, Finset.sum_filter]

lemma theta_diff {m n : ℕ} (hmn : m ≤ n) :
    Chebyshev.theta (n : ℝ) - Chebyshev.theta (m : ℝ) =
      ∑ p ∈ (Ioc m n).filter Nat.Prime, Real.log p := by
  rw [theta_nat, theta_nat, Finset.sum_filter,
    ← Finset.sum_Ioc_consecutive _ (Nat.zero_le m) hmn]
  ring

lemma D_bounds (n : ℕ) (hn : (10 : ℝ) ^ 14 ≤ n) :
    (n : ℝ) / 4 ≤ Chebyshev.theta (n : ℝ) - Chebyshev.theta ((n / 2 : ℕ) : ℝ) ∧
    Chebyshev.theta (n : ℝ) - Chebyshev.theta ((n / 2 : ℕ) : ℝ) ≤ 3 * (n : ℝ) / 4 := by
  have hn1 : (1 : ℝ) ≤ n := le_trans (by norm_num) hn
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hnat0 : (10 : ℕ) ^ 14 ≤ n := by exact_mod_cast hn
  have hnat : 100000000000000 ≤ n := by
    norm_num at hnat0
    exact hnat0
  have hm1n : 1 ≤ n / 2 := by omega
  have hs1n : 1 ≤ n / 7 := by omega
  have hm1 : (1 : ℝ) ≤ ((n / 2 : ℕ) : ℝ) := by exact_mod_cast hm1n
  have hs1 : (1 : ℝ) ≤ ((n / 7 : ℕ) : ℝ) := by exact_mod_cast hs1n
  have hmle : ((n / 2 : ℕ) : ℝ) ≤ (n : ℝ) / 2 := by
    rw [le_div_iff₀ (by norm_num)]
    exact_mod_cast Nat.div_mul_le_self n 2
  have hsle : ((n / 7 : ℕ) : ℝ) ≤ (n : ℝ) / 7 := by
    rw [le_div_iff₀ (by norm_num)]
    exact_mod_cast Nat.div_mul_le_self n 7
  have hmn : ((n / 2 : ℕ) : ℝ) ≤ n := by linarith
  have hsn : ((n / 7 : ℕ) : ℝ) ≤ n := by linarith
  have E := err_bound n hn
  have k1 := key1 n
  have k4 := key4 n (by omega)
  have k2 := key2 n
  have k3 := key3 n
  have pn := Chebyshev.psi_sub_theta_le hn1
  have pm := Chebyshev.psi_sub_theta_le hm1
  have tpn := Chebyshev.theta_le_psi (n : ℝ)
  have tpm := Chebyshev.theta_le_psi ((n / 2 : ℕ) : ℝ)
  have pls := Chebyshev.psi_le hs1
  have l4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    norm_num
  rw [l4] at pls
  have l2n := mul_le_mul_of_nonneg_right Real.log_two_lt_d9.le hn0
  have l2n' := mul_le_mul_of_nonneg_right Real.log_two_gt_d9.le hn0
  have l2p : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hsl : Real.sqrt ((n / 2 : ℕ) : ℝ) * Real.log ((n / 2 : ℕ) : ℝ) ≤
      Real.sqrt n * Real.log n :=
    mul_le_mul (Real.sqrt_le_sqrt hmn) (Real.log_le_log (by linarith) hmn)
      (Real.log_nonneg hm1) (Real.sqrt_nonneg _)
  have hsl7 : Real.sqrt ((n / 7 : ℕ) : ℝ) * Real.log ((n / 7 : ℕ) : ℝ) ≤
      Real.sqrt n * Real.log n :=
    mul_le_mul (Real.sqrt_le_sqrt hsn) (Real.log_le_log (by linarith) hsn)
      (Real.log_nonneg hs1) (Real.sqrt_nonneg _)
  have hS0 : 0 ≤ Real.sqrt (n : ℝ) * Real.log n :=
    mul_nonneg (Real.sqrt_nonneg _) (Real.log_nonneg hn1)
  have hl1 : Real.log ((n : ℝ) + 1) ≤ Real.log ((n : ℝ) + 6) :=
    Real.log_le_log (by linarith) (by linarith)
  have hl6 : 0 ≤ Real.log ((n : ℝ) + 6) := Real.log_nonneg (by linarith)
  have hmul : Real.log 2 * ((n / 7 : ℕ) : ℝ) ≤ Real.log 2 * ((n : ℝ) / 7) :=
    mul_le_mul_of_nonneg_left hsle l2p
  constructor
  · nlinarith
  · nlinarith

end OMA.E67

theorem OMA.E67.main_bound : ∀ δ : ℝ, 0 < δ → δ ≤ 1 / 4 →
    ∃ H₀ : ℕ, 2 ≤ H₀ ∧ ∀ H : ℕ, H₀ ≤ H →
      let P_H : Finset ℕ :=
        (Finset.Icc (Nat.ceil (δ * (H : ℝ) / 2)) (Nat.floor (δ * (H : ℝ)))).filter Nat.Prime
      1 / (4 * Real.log (H : ℝ)) ≤ (∑ p ∈ P_H, (1 : ℝ) / (p : ℝ)) ∧
      (∑ p ∈ P_H, (1 : ℝ) / (p : ℝ)) ≤ 2 / Real.log (H : ℝ) := by
  intro δ hδ hδ4
  refine ⟨max 2 (max ⌈((10 : ℝ) ^ 14 + 1) / δ⌉₊ ⌈(4 / δ) ^ 10⌉₊), le_max_left _ _, ?_⟩
  intro H hH
  have hH1 : ⌈((10 : ℝ) ^ 14 + 1) / δ⌉₊ ≤ H :=
    le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hH
  have hH2 : ⌈(4 / δ) ^ 10⌉₊ ≤ H :=
    le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hH
  have hy1 : (10 : ℝ) ^ 14 + 1 ≤ δ * H := by
    have h := Nat.ceil_le.mp hH1
    rwa [div_le_iff₀ hδ, mul_comm] at h
  have hHδ : (4 / δ) ^ 10 ≤ (H : ℝ) := Nat.ceil_le.mp hH2
  show 1 / (4 * Real.log (H : ℝ)) ≤
      (∑ p ∈ (Finset.Icc ⌈δ * (H : ℝ) / 2⌉₊ ⌊δ * (H : ℝ)⌋₊).filter Nat.Prime,
        (1 : ℝ) / (p : ℝ)) ∧
    (∑ p ∈ (Finset.Icc ⌈δ * (H : ℝ) / 2⌉₊ ⌊δ * (H : ℝ)⌋₊).filter Nat.Prime,
        (1 : ℝ) / (p : ℝ)) ≤ 2 / Real.log (H : ℝ)
  have hbig : (0 : ℝ) < 10 ^ 14 := by norm_num
  have hHpos : (0 : ℝ) < H := by
    by_contra h
    have h := not_lt.mp h
    have h1 : δ * (H : ℝ) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hδ.le h
    linarith
  have hyH0 : δ * (H : ℝ) ≤ H := by
    nlinarith [mul_le_mul_of_nonneg_right hδ4 hHpos.le]
  obtain ⟨y, hy⟩ : ∃ y : ℝ, y = δ * (H : ℝ) := ⟨_, rfl⟩
  rw [← hy] at hy1 hyH0 ⊢
  obtain ⟨n, hn⟩ : ∃ n : ℕ, n = ⌊y⌋₊ := ⟨_, rfl⟩
  rw [← hn]
  have hy0 : 0 ≤ y := by linarith
  have hny : (n : ℝ) ≤ y := by
    rw [hn]
    exact Nat.floor_le hy0
  have hyn : y < (n : ℝ) + 1 := by
    rw [hn]
    exact Nat.lt_floor_add_one y
  have hnbig : (10 : ℝ) ^ 14 ≤ n := by linarith
  have hm : ⌊y / 2⌋₊ = n / 2 := by
    rw [hn]
    exact Nat.floor_div_ofNat y 2
  obtain ⟨hDl, hDu⟩ := OMA.E67.D_bounds n hnbig
  rw [OMA.E67.theta_diff (Nat.div_le_self n 2)] at hDl hDu
  have hnat0 : (10 : ℕ) ^ 14 ≤ n := by exact_mod_cast hnbig
  have hnat : 100000000000000 ≤ n := by
    norm_num at hnat0
    exact hnat0
  obtain ⟨m, hmdef⟩ : ∃ m : ℕ, m = n / 2 := ⟨_, rfl⟩
  rw [← hmdef] at hDl hDu hm
  have hm7 : 3 * n ≤ 7 * m := by omega
  have hmn : m ≤ n := by omega
  have hmbig : 10000000000000 ≤ m := by omega
  have hm7' : 3 * (n : ℝ) ≤ 7 * (m : ℝ) := by exact_mod_cast hm7
  have hmbig' : (10000000000000 : ℝ) ≤ m := by exact_mod_cast hmbig
  have hmpos : (0 : ℝ) < m := by linarith
  have hnpos : (0 : ℝ) < n := by linarith
  have hn1 : (1 : ℝ) < n := by linarith
  have hm1 : (1 : ℝ) < m := by linarith
  have hLn : 0 < Real.log n := Real.log_pos hn1
  have hLm : 0 < Real.log m := Real.log_pos hm1
  have hnH : (n : ℝ) ≤ H := by linarith
  have hH1' : (1 : ℝ) < H := by linarith
  have hLH : 0 < Real.log H := Real.log_pos hH1'
  constructor
  · have hsub : (Finset.Ioc m n).filter Nat.Prime ⊆
        (Finset.Icc ⌈y / 2⌉₊ n).filter Nat.Prime := by
      intro p hp
      obtain ⟨hpI, hpp⟩ := Finset.mem_filter.mp hp
      obtain ⟨hpm, hpn⟩ := Finset.mem_Ioc.mp hpI
      refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.ceil_le.mpr ?_, hpn⟩, hpp⟩
      have h1 := Nat.lt_floor_add_one (y / 2)
      rw [hm] at h1
      have h2 : (m : ℝ) + 1 ≤ p := by exact_mod_cast hpm
      linarith
    have hterm : ∀ p ∈ (Finset.Ioc m n).filter Nat.Prime,
        Real.log p / ((n : ℝ) * Real.log n) ≤ 1 / (p : ℝ) := by
      intro p hp
      obtain ⟨hpI, hpp⟩ := Finset.mem_filter.mp hp
      obtain ⟨hpm, hpn⟩ := Finset.mem_Ioc.mp hpI
      have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hpp.one_lt.le
      have hpn' : (p : ℝ) ≤ n := by exact_mod_cast hpn
      rw [div_le_div_iff₀ (mul_pos hnpos hLn) (by linarith)]
      have h1 : Real.log p ≤ Real.log n := Real.log_le_log (by linarith) hpn'
      have h2 : Real.log p * p ≤ Real.log n * n :=
        mul_le_mul h1 hpn' (by linarith) hLn.le
      linarith
    calc 1 / (4 * Real.log (H : ℝ)) ≤ 1 / (4 * Real.log (n : ℝ)) := by
          apply one_div_le_one_div_of_le (by linarith)
          have h := Real.log_le_log hnpos hnH
          linarith
      _ = ((n : ℝ) / 4) / ((n : ℝ) * Real.log n) := by
          field_simp
      _ ≤ (∑ p ∈ (Finset.Ioc m n).filter Nat.Prime, Real.log p) / ((n : ℝ) * Real.log n) :=
          div_le_div_of_nonneg_right hDl (mul_pos hnpos hLn).le
      _ = ∑ p ∈ (Finset.Ioc m n).filter Nat.Prime, Real.log p / ((n : ℝ) * Real.log n) := by
          rw [Finset.sum_div]
      _ ≤ ∑ p ∈ (Finset.Ioc m n).filter Nat.Prime, 1 / (p : ℝ) := Finset.sum_le_sum hterm
      _ ≤ ∑ p ∈ (Finset.Icc ⌈y / 2⌉₊ n).filter Nat.Prime, 1 / (p : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun p _ _ => by positivity)
  · have hmceil : m ≤ ⌈y / 2⌉₊ := by
      rw [← hm]
      exact Nat.floor_le_ceil _
    have hsub : (Finset.Icc ⌈y / 2⌉₊ n).filter Nat.Prime ⊆
        insert m ((Finset.Ioc m n).filter Nat.Prime) := by
      intro p hp
      obtain ⟨hpI, hpp⟩ := Finset.mem_filter.mp hp
      obtain ⟨hpc, hpn⟩ := Finset.mem_Icc.mp hpI
      rcases Nat.eq_or_lt_of_le (hmceil.trans hpc) with h | h
      · rw [← h]
        exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem
          (Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨h, hpn⟩, hpp⟩)
    have hnotin : m ∉ (Finset.Ioc m n).filter Nat.Prime := by
      intro h
      have h1 := (Finset.mem_Ioc.mp (Finset.mem_filter.mp h).1).1
      omega
    have hterm : ∀ p ∈ (Finset.Ioc m n).filter Nat.Prime,
        1 / (p : ℝ) ≤ Real.log p / ((m : ℝ) * Real.log m) := by
      intro p hp
      obtain ⟨hpI, hpp⟩ := Finset.mem_filter.mp hp
      obtain ⟨hpm, hpn⟩ := Finset.mem_Ioc.mp hpI
      have hmp : (m : ℝ) ≤ p := by exact_mod_cast hpm.le
      rw [div_le_div_iff₀ (by linarith) (mul_pos hmpos hLm)]
      have h1 : Real.log m ≤ Real.log p := Real.log_le_log hmpos hmp
      have h2 : (m : ℝ) * Real.log m ≤ p * Real.log p :=
        mul_le_mul hmp h1 hLm.le (by linarith)
      linarith
    have hlogm : 20 * Real.log m ≤ m := by
      obtain ⟨s, hs⟩ : ∃ s : ℝ, s = Real.sqrt m := ⟨_, rfl⟩
      have hs2 : s ^ 2 = m := by
        rw [hs]
        exact Real.sq_sqrt hmpos.le
      have hs0 : 0 ≤ s := by
        rw [hs]
        exact Real.sqrt_nonneg _
      have hs40 : 40 ≤ s := by
        by_contra h
        have h := not_le.mp h
        have h1 : s ^ 2 < 40 ^ 2 := pow_lt_pow_left₀ h hs0 (by norm_num)
        rw [hs2] at h1
        norm_num at h1
        linarith
      have hsl : Real.log s ≤ s - 1 := Real.log_le_sub_one_of_pos (by linarith)
      have hlm : Real.log m = 2 * Real.log s := by
        rw [← hs2, Real.log_pow]
        norm_num
      rw [hlm, ← hs2]
      nlinarith
    have hmy : y / 4 ≤ m := by linarith
    have hpow : (H : ℝ) ^ 9 ≤ (m : ℝ) ^ 10 := by
      have h1 : (δ / 4) ^ 10 * (4 / δ) ^ 10 = 1 := by
        rw [← mul_pow]
        have h2 : δ / 4 * (4 / δ) = 1 := by field_simp
        rw [h2, one_pow]
      have h3 : 1 ≤ (δ / 4) ^ 10 * (H : ℝ) := by
        calc (1 : ℝ) = (δ / 4) ^ 10 * (4 / δ) ^ 10 := h1.symm
          _ ≤ (δ / 4) ^ 10 * (H : ℝ) := mul_le_mul_of_nonneg_left hHδ (by positivity)
      have h4 : (y / 4) ^ 10 = (δ / 4) ^ 10 * (H : ℝ) * (H : ℝ) ^ 9 := by
        rw [hy]
        ring
      calc (H : ℝ) ^ 9 = 1 * (H : ℝ) ^ 9 := (one_mul _).symm
        _ ≤ (δ / 4) ^ 10 * (H : ℝ) * (H : ℝ) ^ 9 :=
            mul_le_mul_of_nonneg_right h3 (by positivity)
        _ = (y / 4) ^ 10 := h4.symm
        _ ≤ (m : ℝ) ^ 10 := pow_le_pow_left₀ (by linarith) hmy 10
    have hlogs : 9 * Real.log H ≤ 10 * Real.log m := by
      have h := Real.log_le_log (by positivity) hpow
      rw [Real.log_pow, Real.log_pow] at h
      push_cast at h
      linarith
    have e1 : 1 / (m : ℝ) ≤ (1 / 20) / Real.log m := by
      rw [div_le_div_iff₀ hmpos hLm]
      linarith
    have e2 : (3 * (n : ℝ) / 4) / ((m : ℝ) * Real.log m) ≤ (7 / 4) / Real.log m := by
      rw [div_le_div_iff₀ (mul_pos hmpos hLm) hLm]
      nlinarith [mul_le_mul_of_nonneg_right hm7' hLm.le]
    have e3 : (1 / 20) / Real.log m + (7 / 4) / Real.log m ≤ 2 / Real.log H := by
      rw [← add_div, div_le_div_iff₀ hLm hLH]
      linarith
    calc ∑ p ∈ (Finset.Icc ⌈y / 2⌉₊ n).filter Nat.Prime, 1 / (p : ℝ)
        ≤ ∑ p ∈ insert m ((Finset.Ioc m n).filter Nat.Prime), 1 / (p : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun p _ _ => by positivity)
      _ = 1 / (m : ℝ) + ∑ p ∈ (Finset.Ioc m n).filter Nat.Prime, 1 / (p : ℝ) :=
          Finset.sum_insert hnotin
      _ ≤ 1 / (m : ℝ) + ∑ p ∈ (Finset.Ioc m n).filter Nat.Prime,
            Real.log p / ((m : ℝ) * Real.log m) :=
          add_le_add le_rfl (Finset.sum_le_sum hterm)
      _ = 1 / (m : ℝ) + (∑ p ∈ (Finset.Ioc m n).filter Nat.Prime, Real.log p) /
            ((m : ℝ) * Real.log m) := by
          rw [Finset.sum_div]
      _ ≤ 1 / (m : ℝ) + (3 * (n : ℝ) / 4) / ((m : ℝ) * Real.log m) :=
          add_le_add le_rfl (div_le_div_of_nonneg_right hDu (mul_pos hmpos hLm).le)
      _ ≤ (1 / 20) / Real.log m + (7 / 4) / Real.log m := add_le_add e1 e2
      _ ≤ 2 / Real.log H := e3

theorem OMA.solution : OMA.R_Erdos67_erdos_67_variants_complex_R1_H2_R1_H1_R1_H3_R1.H1 := by
  exact OMA.E67.main_bound
