import OMAStatements.S_oeis_a290694

open Finset

namespace A290694Aux

lemma key (n m : ℕ) :
    ∑ j ∈ range (m + 2), (-1 : ℤ) ^ j * ((m + 1).choose j : ℤ) * (j : ℤ) ^ (n + 1) =
      (m + 1 : ℤ) * (∑ j ∈ range (m + 2), (-1 : ℤ) ^ j * ((m + 1).choose j : ℤ) * (j : ℤ) ^ n -
        ∑ j ∈ range (m + 1), (-1 : ℤ) ^ j * (m.choose j : ℤ) * (j : ℤ) ^ n) := by
  have e1 : ∀ i : ℕ, ((m + 1).choose (i + 1) : ℤ) * ((i + 1 : ℕ) : ℤ) = (m + 1) * (m.choose i : ℤ) := by
    intro i
    have := Nat.add_one_mul_choose_eq m i
    push_cast at this ⊢
    linarith
  rw [sum_range_succ', sum_range_succ' (fun j => (-1 : ℤ) ^ j * ((m + 1).choose j : ℤ) * (j : ℤ) ^ n),
    sum_range_succ' (fun j => (-1 : ℤ) ^ j * (m.choose j : ℤ) * (j : ℤ) ^ n)]
  have h1 : ∑ i ∈ range (m + 1), (-1 : ℤ) ^ (i + 1) * ((m + 1).choose (i + 1) : ℤ) * (((i + 1 : ℕ) : ℤ)) ^ (n + 1) =
      (m + 1 : ℤ) * ∑ i ∈ range (m + 1), (-1 : ℤ) ^ (i + 1) * (m.choose i : ℤ) * (((i + 1 : ℕ) : ℤ)) ^ n := by
    rw [mul_sum]; apply sum_congr rfl; intro i _
    rw [pow_succ _ n]
    have := e1 i
    linear_combination ((-1 : ℤ) ^ (i + 1) * (((i + 1 : ℕ) : ℤ)) ^ n) * this
  have h2 : ∑ i ∈ range (m + 1), (-1 : ℤ) ^ (i + 1) * ((m + 1).choose (i + 1) : ℤ) * (((i + 1 : ℕ) : ℤ)) ^ n =
      ∑ i ∈ range (m + 1), (-1 : ℤ) ^ (i + 1) * (m.choose i : ℤ) * (((i + 1 : ℕ) : ℤ)) ^ n +
      ∑ i ∈ range m, (-1 : ℤ) ^ (i + 1) * (m.choose (i + 1) : ℤ) * (((i + 1 : ℕ) : ℤ)) ^ n := by
    have : ∑ i ∈ range m, (-1 : ℤ) ^ (i + 1) * (m.choose (i + 1) : ℤ) * (((i + 1 : ℕ) : ℤ)) ^ n =
        ∑ i ∈ range (m + 1), (-1 : ℤ) ^ (i + 1) * (m.choose (i + 1) : ℤ) * (((i + 1 : ℕ) : ℤ)) ^ n := by
      rw [sum_range_succ, Nat.choose_succ_self]; simp
    rw [this, ← sum_add_distrib]
    apply sum_congr rfl; intro i _
    rw [Nat.choose_succ_succ]; push_cast; ring
  simp only [Nat.choose_zero_right, pow_zero, Nat.cast_zero, Nat.cast_one, one_mul,
    zero_pow (Nat.succ_ne_zero n), add_zero]
  rw [h1, h2]
  ring

/-- m! * S2(n, m) = (-1)^m * sum_j (-1)^j C(m, j) j^n. -/
lemma stir_formula (n : ℕ) : ∀ m : ℕ, ((m.factorial * Nat.stirlingSecond n m : ℕ) : ℤ) =
    (-1) ^ m * ∑ j ∈ range (m + 1), (-1 : ℤ) ^ j * (m.choose j : ℤ) * (j : ℤ) ^ n := by
  induction n with
  | zero =>
    intro m
    have h := Int.alternating_sum_range_choose (n := m)
    simp only [pow_zero, mul_one]
    rw [h]
    rcases m with _ | m
    · simp
    · simp
  | succ n ih =>
    intro m
    rcases m with _ | m
    · simp
    · rw [Nat.stirlingSecond_succ_succ, key]
      have h1 := ih (m + 1)
      have h0 := ih m
      rw [Nat.factorial_succ] at h1 ⊢
      push_cast at h1 h0 ⊢
      rw [pow_succ]
      linear_combination (↑m + 1 : ℤ) * h1 + (↑m + 1 : ℤ) * h0

lemma choose_pred (p : ℕ) (hp : p.Prime) : ∀ j : ℕ, j < p →
    (((p - 1).choose j : ℕ) : ZMod p) * (-1) ^ j = 1 := by
  intro j
  induction j with
  | zero => intro _; simp
  | succ j ih =>
    intro hj
    have hpj : p ∣ p.choose (j + 1) := hp.dvd_choose_self (Nat.succ_ne_zero j) hj
    have hc : (p - 1).choose (j + 1) + (p - 1).choose j = p.choose (j + 1) := by
      have := Nat.choose_succ_succ (p - 1) j
      have hp1 : (p - 1).succ = p := by have := hp.one_lt; omega
      rw [hp1] at this
      simp only [Nat.succ_eq_add_one] at this
      omega
    have hz : ((p.choose (j + 1) : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hpj
    have hc' : (((p - 1).choose (j + 1) : ℕ) : ZMod p) = -(((p - 1).choose j : ℕ) : ZMod p) := by
      rw [← hc, Nat.cast_add] at hz
      linear_combination hz
    rw [hc', pow_succ]
    linear_combination ih (by omega)

lemma neg_one_pow_pred (p : ℕ) (hp : p.Prime) : ((-1 : ZMod p)) ^ (p - 1) = 1 := by
  rcases hp.eq_two_or_odd' with h | h
  · subst h; decide
  · have : Even (p - 1) := by
      rcases h with ⟨r, hr⟩; exact ⟨r, by omega⟩
    exact this.neg_one_pow

lemma power_sum (p : ℕ) [hp : Fact p.Prime] (n : ℕ) (hn : 1 ≤ n) :
    ∑ j ∈ range p, ((j : ℕ) : ZMod p) ^ n = if p - 1 ∣ n then -1 else 0 := by
  classical
  have hbij : ∑ j ∈ range p, ((j : ℕ) : ZMod p) ^ n = ∑ x : ZMod p, x ^ n := by
    apply Finset.sum_nbij' (fun j : ℕ => (j : ZMod p)) (fun x : ZMod p => x.val)
    · intro j _; simp
    · intro x _; simp [ZMod.val_lt]
    · intro j hj; simp [ZMod.val_natCast, Nat.mod_eq_of_lt (mem_range.mp hj)]
    · intro x _; simp
    · intro j _; rfl
  rw [hbij]
  have hn0 : n ≠ 0 := by omega
  let φ : (ZMod p)ˣ ↪ ZMod p := ⟨fun x ↦ x, Units.val_injective⟩
  have hmap : univ.map φ = univ \ {0} := by
    ext x
    simpa only [mem_map, mem_univ, Function.Embedding.coeFn_mk, true_and, mem_sdiff,
      mem_singleton, φ] using! isUnit_iff_ne_zero
  have := FiniteField.sum_pow_units (ZMod p) n
  rw [ZMod.card] at this
  calc ∑ x : ZMod p, x ^ n = ∑ x ∈ univ \ {(0 : ZMod p)}, x ^ n := by
        rw [← sum_sdiff ({0} : Finset (ZMod p)).subset_univ, sum_singleton, zero_pow hn0, add_zero]
    _ = ∑ x : (ZMod p)ˣ, (x ^ n : ZMod p) := by simp [φ, ← hmap, univ.sum_map φ]
    _ = _ := this

lemma prime_dvd_iff (p n : ℕ) (hp : p.Prime) (hn : 1 ≤ n) :
    p ∣ Nat.stirlingSecond n (p - 1) * (p - 1).factorial ↔ ¬ (p - 1) ∣ n := by
  have := Fact.mk hp
  have hf := stir_formula n (p - 1)
  have hcast : (((p - 1).factorial * Nat.stirlingSecond n (p - 1) : ℕ) : ZMod p) =
      if p - 1 ∣ n then -1 else 0 := by
    have h1 := congrArg (fun z : ℤ => (z : ZMod p)) hf
    simp only [Int.cast_natCast] at h1
    rw [h1]
    push_cast
    rw [Nat.sub_add_cancel hp.one_lt.le, neg_one_pow_pred p hp, one_mul]
    rw [← power_sum p n hn]
    apply sum_congr rfl
    intro j hj
    have := choose_pred p hp j (mem_range.mp hj)
    linear_combination ((j : ZMod p) ^ n) * this
  rw [mul_comm, ← ZMod.natCast_eq_zero_iff, hcast]
  split_ifs with h
  · simp [h]
  · simp [h]

lemma mul_dvd_fact (a b m : ℕ) (h0 : 0 < a) (hab : a < b) (hbm : b ≤ m) : a * b ∣ m.factorial := by
  have h1 : a ∣ (b - 1).factorial := Nat.dvd_factorial h0 (by omega)
  have h2 : b * (b - 1).factorial = b.factorial := Nat.mul_factorial_pred (by omega)
  have h3 : b * a ∣ b * (b - 1).factorial := Nat.mul_dvd_mul_left b h1
  rw [h2, mul_comm] at h3
  exact h3.trans (Nat.factorial_dvd_factorial hbm)

lemma comp_dvd_fact (k : ℕ) (hk : 2 ≤ k) (hnp : ¬ k.Prime) (h4 : k ≠ 4) : k ∣ (k - 1).factorial := by
  have hk1 : k ≠ 1 := by omega
  set a := k.minFac with ha
  have hapr : a.Prime := Nat.minFac_prime hk1
  have hadvd : a ∣ k := Nat.minFac_dvd k
  obtain ⟨b, hb⟩ := hadvd
  have ha2 : 2 ≤ a := hapr.two_le
  have hsq : a ^ 2 ≤ k := Nat.minFac_sq_le_self (by omega) hnp
  have hab : a ≤ b := by
    rw [hb, pow_two] at hsq
    exact Nat.le_of_mul_le_mul_left hsq (by omega)
  rcases Nat.lt_or_ge a b with hlt | hge
  · have : 2 * b ≤ a * b := Nat.mul_le_mul_right b ha2
    have hd := mul_dvd_fact a b (k - 1) (by omega) hlt (by omega)
    exact (dvd_of_eq hb).trans hd
  · have hba : b = a := le_antisymm hge hab
    subst hba
    have ha3 : 3 ≤ a := by
      rcases Nat.lt_or_ge a 3 with h | h
      · exfalso; apply h4; interval_cases a; simp [hb]
      · exact h
    have hd : a * (2 * a) ∣ (k - 1).factorial := by
      apply mul_dvd_fact a (2 * a) (k - 1) (by omega) (by omega)
      have : 3 * a ≤ a * a := Nat.mul_le_mul_right a ha3
      omega
    exact (dvd_of_eq hb).trans ((Dvd.intro 2 (by ring) : a * a ∣ a * (2 * a)).trans hd)

lemma four_dvd (n : ℕ) (hn : Even n) (h2 : 2 ≤ n) :
    4 ∣ Nat.stirlingSecond n 3 * (3 : ℕ).factorial := by
  have hf := stir_formula n 3
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at hf
  norm_num [Nat.choose] at hf
  obtain ⟨t, ht⟩ := hn
  obtain ⟨u, rfl⟩ : ∃ u, t = u + 1 := ⟨t - 1, by omega⟩
  have hn' : n = 2 * u + 2 := by omega
  subst hn'
  have h9 : (8 : ℤ) ∣ 9 ^ u - 1 := by
    have := sub_dvd_pow_sub_pow (9 : ℤ) 1 u
    simpa using this
  have key : (4 : ℤ) ∣ ((Nat.stirlingSecond (2 * u + 2) 3 * (3 : ℕ).factorial : ℕ) : ℤ) := by
    have e : ((Nat.stirlingSecond (2 * u + 2) 3 * (3 : ℕ).factorial : ℕ) : ℤ) =
        6 * ((Nat.stirlingSecond (2 * u + 2) 3 : ℕ) : ℤ) := by
      push_cast [Nat.factorial]; ring
    rw [e, hf]
    obtain ⟨c, hc⟩ := h9
    refine ⟨18 * c + 3 - 3 * 4 ^ u, ?_⟩
    have e3 : (3 : ℤ) ^ (2 * u + 2) = 9 * 9 ^ u := by rw [pow_add, pow_mul]; norm_num; ring
    have e2 : (2 : ℤ) ^ (2 * u + 2) = 4 * 4 ^ u := by rw [pow_add, pow_mul]; norm_num; ring
    rw [e3, e2, zero_pow (by omega)]
    linear_combination (9 : ℤ) * hc
  exact_mod_cast key

lemma comp_dvd (k n : ℕ) (hk2 : 2 ≤ k) (hnp : ¬ k.Prime) (hn : Even n) (hkn : k ≤ n + 1) :
    k ∣ Nat.stirlingSecond n (k - 1) * (k - 1).factorial := by
  by_cases h4 : k = 4
  · subst h4
    exact four_dvd n hn (by omega)
  · exact (comp_dvd_fact k hk2 hnp h4).mul_left _

open OMA.S_oeis_a290694 in
lemma C_eq (n k : ℕ) : C n k = ((((-1 : ℤ) ^ (n + k + 1) *
    ((Nat.stirlingSecond n (k - 1) * (k - 1).factorial : ℕ) : ℤ)) : ℤ) : ℚ) / ((k : ℤ) : ℚ) := by
  simp only [C]; push_cast; ring

open OMA.S_oeis_a290694 in
lemma den_of_dvd (n k : ℕ) (hk : 0 < k)
    (h : k ∣ Nat.stirlingSecond n (k - 1) * (k - 1).factorial) : (C n k).den = 1 := by
  obtain ⟨c, hc⟩ := h
  have hk' : (k : ℚ) ≠ 0 := by exact_mod_cast hk.ne'
  have e : C n k = (((-1 : ℤ) ^ (n + k + 1) * (c : ℤ) : ℤ) : ℚ) := by
    simp only [C]
    rw [hc]
    field_simp
    push_cast
    ring
  rw [e, Rat.den_intCast]

open OMA.S_oeis_a290694 in
lemma den_of_prime (n k : ℕ) (hk : k.Prime)
    (h : ¬ k ∣ Nat.stirlingSecond n (k - 1) * (k - 1).factorial) : (C n k).den = k := by
  have hcop : Nat.Coprime ((-1 : ℤ) ^ (n + k + 1) *
      ((Nat.stirlingSecond n (k - 1) * (k - 1).factorial : ℕ) : ℤ)).natAbs ((k : ℤ)).natAbs := by
    rw [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_neg, Int.natAbs_one, one_pow, one_mul,
      Int.natAbs_natCast, Int.natAbs_natCast]
    exact ((Nat.Prime.coprime_iff_not_dvd hk).mpr h).symm
  have := Rat.den_div_eq_of_coprime (by exact_mod_cast hk.pos) hcop
  rw [C_eq]
  exact_mod_cast this

open OMA.S_oeis_a290694 in
theorem solve : ∀ n k : ℕ, 2 ≤ n → Even n → 2 ≤ k →
    (k ∈ (clausen n).primeFactors ↔ k = (C n k).den) ∧
      (k = (C n k).den ↔ ¬ k ∣ Nat.stirlingSecond n (k - 1) * Nat.factorial (k - 1)) := by
  intro n k hn2 hn hk2
  have hn1 : 1 ≤ n := by omega
  have hcl : k ∈ (clausen n).primeFactors ↔ k.Prime ∧ (k - 1) ∣ n := by
    unfold clausen
    rw [Nat.primeFactors_prod (fun p hp => (mem_filter.mp hp).2.1)]
    simp only [mem_filter, mem_range]
    constructor
    · rintro ⟨_, h⟩; exact h
    · intro h
      refine ⟨?_, h⟩
      have := Nat.le_of_dvd (by omega) h.2
      omega
  by_cases hkn : k ≤ n + 1
  · by_cases hpk : k.Prime
    · have key := prime_dvd_iff k n hpk hn1
      by_cases hd : (k - 1) ∣ n
      · have hnd : ¬ k ∣ Nat.stirlingSecond n (k - 1) * (k - 1).factorial := fun h => key.mp h hd
        have hden := den_of_prime n k hpk hnd
        exact ⟨⟨fun _ => hden.symm, fun _ => hcl.mpr ⟨hpk, hd⟩⟩, ⟨fun _ => hnd, fun _ => hden.symm⟩⟩
      · have hdv := key.mpr hd
        have hden := den_of_dvd n k (by omega) hdv
        refine ⟨⟨fun h => absurd (hcl.mp h).2 hd, fun h => by omega⟩,
          ⟨fun h => by omega, fun h => absurd hdv h⟩⟩
    · have hdv := comp_dvd k n hk2 hpk hn hkn
      have hden := den_of_dvd n k (by omega) hdv
      refine ⟨⟨fun h => absurd (hcl.mp h).1 hpk, fun h => by omega⟩,
        ⟨fun h => by omega, fun h => absurd hdv h⟩⟩
  · have h0 : Nat.stirlingSecond n (k - 1) = 0 := Nat.stirlingSecond_eq_zero_of_lt (by omega)
    have hdv : k ∣ Nat.stirlingSecond n (k - 1) * (k - 1).factorial := by rw [h0, zero_mul]; exact dvd_zero k
    have hden := den_of_dvd n k (by omega) hdv
    have hnd : ¬ (k - 1) ∣ n := fun h => by have := Nat.le_of_dvd (by omega) h; omega
    refine ⟨⟨fun h => absurd (hcl.mp h).2 hnd, fun h => by omega⟩,
      ⟨fun h => by omega, fun h => absurd hdv h⟩⟩

end A290694Aux

open OMA.S_oeis_a290694 in
theorem OMA.solution : type_of% @OMA.S_oeis_a290694.main := A290694Aux.solve

-- The statement statements/oeis-a290694.lean is now merged upstream; this proof was re-checked against it (tools/check.sh: accepted).
