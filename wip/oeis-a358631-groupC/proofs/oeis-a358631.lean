import OMAStatements.S_oeis_a358631

/-!
Skeleton for oeis-a358631 (Kurkov's four conjectures). Route: A358631_ROUTE.md on opus-lane/targets.
Every lemma below carries a `sorry` body to be filled in by a separate lane; `OMA.solution` is
assembled from them. Lemma numbering follows the route (Step 0 to Step 7).
-/

namespace OMA.A358631Proof

open OMA.S_oeis_a358631

/-- Shorthand for A347205. -/
abbrev a (n : ℕ) : ℕ := A347205 n

/-- The row polynomial `Q_n(x) = Σ_{i=1}^{wt n + 2} x^(i-1) T(n,i)`. -/
def Q (n : ℕ) (x : ℤ) : ℤ := ∑ i ∈ Finset.Icc 1 (wt n + 2), x ^ (i - 1) * (T n i : ℤ)

/-- `H(n,j,w) = Σ_{k < 2^n, wt k = w} a(2^j k)`. -/
def H (n j w : ℕ) : ℕ := ∑ k ∈ (Finset.range (2 ^ n)).filter (fun k => wt k = w), a (2 ^ j * k)

/-- `ρ(p,q) = Σ_w w! C(p,w) C(q,w)`. -/
def rho (p q : ℕ) : ℕ := ∑ w ∈ Finset.range (q + 1), w.factorial * p.choose w * q.choose w

/-! ## Step 0: fuel and unfolding -/

/-- L01. Fuel independence of `Pf`. -/
theorem L01_Pf_fuel (f n k : ℕ) (h : n < f) : Pf f n k = P n k := by
  sorry

/-- L02. Fuel independence of `af`. -/
theorem L02_af_fuel (f n : ℕ) (h : n < f) : af f n = A347205 n := by
  sorry

/-- L03. Both recursive arguments of `P` are smaller. -/
theorem L03_bounds (n : ℕ) (hn : 0 < n) :
    n - 2 ^ Nat.log 2 n < n ∧ b2 (n - 2 ^ Nat.log 2 n) < n := by
  sorry

/-- L04. Unfolding of `P`. -/
theorem L04_P_zero (k : ℕ) : P 0 k = if k < 3 then 1 else 0 := by
  sorry

theorem L04_P_one (n : ℕ) (hn : 0 < n) : P n 1 = 1 := by
  sorry

theorem L04_P_step (n k : ℕ) (hn : 0 < n) (hk : k ≠ 1) :
    P n k = (wt (n - 2 ^ Nat.log 2 n) + 2) * P (n - 2 ^ Nat.log 2 n) (k - 1) *
        (Nat.log 2 n - b1 n + 1) + P (b2 (n - 2 ^ Nat.log 2 n)) k := by
  sorry

/-- L05. The A347205 recursion. -/
theorem L05_a_zero : a 0 = 1 := by
  sorry

theorem L05_a_odd (k : ℕ) : a (2 * k + 1) = a k := by
  sorry

theorem L05_a_even (h : ℕ) (hh : 0 < h) : a (2 * h) = a h + a (h - 2 ^ padicValNat 2 h) := by
  sorry

/-! ## Step 1: bit facts and the dichotomy -/

/-- L06. Binary weight facts. -/
theorem L06_wt_double (k : ℕ) : wt (2 * k) = wt k := by
  sorry

theorem L06_wt_double_add_one (k : ℕ) : wt (2 * k + 1) = wt k + 1 := by
  sorry

theorem L06_wt_concat (s M y : ℕ) (hy : y < 2 ^ s) : wt (2 ^ s * M + y) = wt M + wt y := by
  sorry

theorem L06_wt_ones (t : ℕ) : wt (2 ^ t - 1) = t := by
  sorry

/-- L07. Dichotomy: all-ones or generic. -/
theorem L07_dichotomy (A : ℕ) :
    (∃ t, A = 2 ^ t - 1) ∨
      ∃ l z y, z < l ∧ y < 2 ^ z ∧ A = 2 ^ (l + 1) - 2 ^ (z + 1) + y := by
  sorry

/-- L08. Leading-bit normal form of `n = 2^L + A`. -/
theorem L08_log (L A : ℕ) (hA : A < 2 ^ L) : Nat.log 2 (2 ^ L + A) = L := by
  sorry

theorem L08_b1 (L A : ℕ) (hA : A < 2 ^ L) :
    b1 (2 ^ L + A) = if A = 0 then 0 else Nat.log 2 A + 1 := by
  sorry

/-- L09. `b2` on all-ones numbers. -/
theorem L09_b2_ones (t : ℕ) : b2 (2 ^ t - 1) = 2 ^ t - 1 := by
  sorry

/-- L10. `b2` and `log` on generic numbers. -/
theorem L10_generic (l z y : ℕ) (hz : z < l) (hy : y < 2 ^ z) :
    Nat.log 2 (2 ^ (l + 1) - 2 ^ (z + 1) + y) = l ∧
      b2 (2 ^ (l + 1) - 2 ^ (z + 1) + y) = 2 ^ (l + 1) - 2 ^ (z + 1) + y + 2 ^ z := by
  sorry

/-! ### Helpers for Group C -/

theorem wt_one : wt 1 = 1 := by
  simp [wt]

theorem wt_zero : wt 0 = 0 := by
  simp [wt]

/-- `wt (2^L + A) = wt A + 1` for `A < 2^L`. -/
theorem wt_top (L A : ℕ) (hA : A < 2 ^ L) : wt (2 ^ L + A) = wt A + 1 := by
  have := L06_wt_concat L 1 A hA
  rw [mul_one, wt_one] at this
  rw [this]; ring

theorem generic_form (l z y : ℕ) (hz : z < l) :
    2 ^ (l + 1) - 2 ^ (z + 1) + y = 2 ^ (z + 1) * (2 ^ (l - z) - 1) + y := by
  have h : 2 ^ (l + 1) = 2 ^ (z + 1) * 2 ^ (l - z) := by
    rw [← pow_add]; congr 1; omega
  rw [h, Nat.mul_sub_one]

theorem wt_generic (l z y : ℕ) (hz : z < l) (hy : y < 2 ^ z) :
    wt (2 ^ (l + 1) - 2 ^ (z + 1) + y) = (l - z) + wt y := by
  rw [generic_form l z y hz, L06_wt_concat (z + 1) _ y (by
    calc y < 2 ^ z := hy
      _ ≤ 2 ^ (z + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)), L06_wt_ones]

theorem wt_generic_b2 (l z y : ℕ) (hz : z < l) (hy : y < 2 ^ z) :
    wt (2 ^ (l + 1) - 2 ^ (z + 1) + y + 2 ^ z) = wt (2 ^ (l + 1) - 2 ^ (z + 1) + y) + 1 := by
  rw [wt_generic l z y hz hy, generic_form l z y hz]
  have e : 2 ^ (z + 1) * (2 ^ (l - z) - 1) + y + 2 ^ z =
      2 ^ (z + 1) * (2 ^ (l - z) - 1) + (2 ^ z + y) := by ring
  have hlt : 2 ^ z + y < 2 ^ (z + 1) := by rw [pow_succ]; omega
  rw [e, L06_wt_concat (z + 1) _ _ hlt, L06_wt_ones, wt_top z y hy]
  ring

theorem generic_pos (l z y : ℕ) (hz : z < l) : 0 < 2 ^ (l + 1) - 2 ^ (z + 1) + y := by
  rw [generic_form l z y hz]
  have h1 : 1 ≤ 2 ^ (l - z) - 1 := by
    have : 2 ≤ 2 ^ (l - z) := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ (l - z) := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have h2 : 0 < 2 ^ (z + 1) := by positivity
  nlinarith

theorem log_ones (t : ℕ) (ht : 1 ≤ t) : Nat.log 2 (2 ^ t - 1) = t - 1 := by
  obtain ⟨s, rfl⟩ : ∃ s, t = s + 1 := ⟨t - 1, by omega⟩
  have hp : 2 ≤ 2 ^ (s + 1) := by
    rw [pow_succ]; have : 1 ≤ 2 ^ s := Nat.one_le_two_pow; omega
  rw [Nat.log_eq_iff (Or.inr ⟨by norm_num, by omega⟩)]
  simp only [Nat.add_sub_cancel]
  constructor
  · rw [pow_succ]; have : 1 ≤ 2 ^ s := Nat.one_le_two_pow; omega
  · have : 1 ≤ 2 ^ (s + 1) := Nat.one_le_two_pow; omega

theorem b1_ones (L t : ℕ) (ht : t ≤ L) : b1 (2 ^ L + (2 ^ t - 1)) = t := by
  have hA : 2 ^ t - 1 < 2 ^ L := by
    have : 2 ^ t ≤ 2 ^ L := Nat.pow_le_pow_right (by norm_num) ht
    have : 1 ≤ 2 ^ t := Nat.one_le_two_pow
    omega
  rw [L08_b1 L _ hA]
  by_cases h0 : t = 0
  · subst h0; simp
  · have h2 : 2 ≤ 2 ^ t := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ t := Nat.pow_le_pow_right (by norm_num) (by omega)
    rw [if_neg (by omega), log_ones t (by omega)]
    omega

/-- `P A 1 = 1` for every `A` (including `A = 0`). -/
theorem P_one_all (A : ℕ) : P A 1 = 1 := by
  rcases Nat.eq_zero_or_pos A with rfl | hA
  · rw [L04_P_zero]; simp
  · exact L04_P_one A hA

/-- Decomposition `n = 2^L + A`, `A < 2^L` with `L = log n`. -/
theorem decomp (n : ℕ) (hn : 0 < n) :
    n = 2 ^ Nat.log 2 n + (n - 2 ^ Nat.log 2 n) ∧ n - 2 ^ Nat.log 2 n < 2 ^ Nat.log 2 n := by
  have h1 := Nat.pow_log_le_self 2 (show n ≠ 0 by omega)
  have h2 := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) n
  rw [pow_succ] at h2
  omega

/-- `Q` as a sum over exponents. -/
theorem Q_eq (n : ℕ) (x : ℤ) :
    Q n x = ∑ e ∈ Finset.range (wt n + 2), x ^ e * (P n (wt n + 2 - e) : ℤ) := by
  unfold Q T
  have h : ∀ (M : ℕ) (f : ℕ → ℤ), ∑ i ∈ Finset.Icc 1 M, f i = ∑ e ∈ Finset.range M, f (e + 1) := by
    intro M f
    induction M with
    | zero => simp
    | succ M ih => rw [Finset.sum_Icc_succ_top (by omega), ih, Finset.sum_range_succ]
  rw [h]
  apply Finset.sum_congr rfl
  intro e he
  simp only [Nat.add_sub_cancel]
  congr 3
  omega


/-! ## Step 2: vanishing -/

/-- L11. `P(n,k) = 0` for `k ≥ wt n + 3`. -/
theorem L11_P_vanish (n k : ℕ) (hk : wt n + 3 ≤ k) : P n k = 0 := by
  induction n using Nat.strong_induction_on generalizing k with
  | _ n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · rw [L04_P_zero, if_neg (by rw [wt_zero] at hk; omega)]
    · obtain ⟨hnd, hA⟩ := decomp n hn
      have hwt : wt n = wt (n - 2 ^ Nat.log 2 n) + 1 := by
        conv_lhs => rw [hnd]
        exact wt_top _ _ hA
      have hbounds := L03_bounds n hn
      rw [L04_P_step n k hn (by omega)]
      have h1 : P (n - 2 ^ Nat.log 2 n) (k - 1) = 0 := ih _ hbounds.1 (k - 1) (by omega)
      have h2 : P (b2 (n - 2 ^ Nat.log 2 n)) k = 0 := by
        apply ih _ hbounds.2
        have : wt (b2 (n - 2 ^ Nat.log 2 n)) ≤ wt (n - 2 ^ Nat.log 2 n) + 1 := by
          rcases L07_dichotomy (n - 2 ^ Nat.log 2 n) with ⟨t, ht⟩ | ⟨l, z, y, hz, hy, hAe⟩
          · rw [ht, L09_b2_ones]; omega
          · rw [hAe, (L10_generic l z y hz hy).2, wt_generic_b2 l z y hz hy]
        omega
      rw [h1, h2]; simp

/-! ## Step 3: row polynomial recursion -/

/-- L12. `Q_0 = 1 + x`. -/
theorem L12_Q_zero (x : ℤ) : Q 0 x = 1 + x := by
  rw [Q_eq, wt_zero]
  simp [Finset.sum_range_succ, L04_P_zero]

/-- L13. Generic case: `Q_n = c Q_A + Q_{b2 A}` with `c = (wt A + 2)(L - l)`. -/
theorem L13_Q_generic (L l z y : ℕ) (hz : z < l) (hy : y < 2 ^ z)
    (hA : 2 ^ (l + 1) - 2 ^ (z + 1) + y < 2 ^ L) (x : ℤ) :
    Q (2 ^ L + (2 ^ (l + 1) - 2 ^ (z + 1) + y)) x =
      ((wt (2 ^ (l + 1) - 2 ^ (z + 1) + y) + 2) * (L - l) : ℕ) *
          Q (2 ^ (l + 1) - 2 ^ (z + 1) + y) x +
        Q (2 ^ (l + 1) - 2 ^ (z + 1) + y + 2 ^ z) x := by
  have hApos := generic_pos l z y hz
  have hlogA := (L10_generic l z y hz hy).1
  have hb2 := (L10_generic l z y hz hy).2
  have hlL : l < L := by
    have h1 := Nat.pow_log_le_self 2 (show 2 ^ (l + 1) - 2 ^ (z + 1) + y ≠ 0 by omega)
    rw [hlogA] at h1
    exact (Nat.pow_lt_pow_iff_right (by norm_num)).mp (lt_of_le_of_lt h1 hA)
  have hnpos : 0 < 2 ^ L + (2 ^ (l + 1) - 2 ^ (z + 1) + y) := by positivity
  have hlog := L08_log L _ hA
  have hsub : 2 ^ L + (2 ^ (l + 1) - 2 ^ (z + 1) + y) -
      2 ^ Nat.log 2 (2 ^ L + (2 ^ (l + 1) - 2 ^ (z + 1) + y)) = 2 ^ (l + 1) - 2 ^ (z + 1) + y := by
    rw [hlog]; omega
  have hb1 : b1 (2 ^ L + (2 ^ (l + 1) - 2 ^ (z + 1) + y)) = l + 1 := by
    rw [L08_b1 L _ hA, if_neg (by omega), hlogA]
  have hwn := wt_top L _ hA
  have hwB := wt_generic_b2 l z y hz hy
  generalize hAg : 2 ^ (l + 1) - 2 ^ (z + 1) + y = A at *
  have hterm : ∀ e ∈ Finset.range (wt A + 2),
      x ^ e * (P (2 ^ L + A) (wt A + 1 + 2 - e) : ℤ) =
        (((wt A + 2) * (L - l) : ℕ) : ℤ) * (x ^ e * (P A (wt A + 2 - e) : ℤ)) +
          x ^ e * (P (A + 2 ^ z) (wt A + 1 + 2 - e) : ℤ) := by
    intro e he
    rw [Finset.mem_range] at he
    rw [L04_P_step _ _ hnpos (by omega), hsub, hlog, hb1, hb2,
      show wt A + 1 + 2 - e - 1 = wt A + 2 - e by omega, show L - (l + 1) + 1 = L - l by omega]
    push_cast; ring
  have hQB : Q (A + 2 ^ z) x =
      ∑ e ∈ Finset.range (wt A + 2), x ^ e * (P (A + 2 ^ z) (wt A + 1 + 2 - e) : ℤ) +
        x ^ (wt A + 2) := by
    rw [Q_eq, hwB, Finset.sum_range_succ, show wt A + 1 + 2 - (wt A + 2) = 1 by omega, P_one_all]
    push_cast; ring
  rw [Q_eq _ x, hwn, Finset.sum_range_succ, show wt A + 1 + 2 - (wt A + 2) = 1 by omega,
    L04_P_one _ hnpos, Finset.sum_congr rfl hterm, Finset.sum_add_distrib, ← Finset.mul_sum, hQB,
    Q_eq A x]
  push_cast; ring

/-- L14. All-ones case: `Q_n = (c + x) Q_A` with `c = (t+2)(L-t+1)`. -/
theorem L14_Q_ones (L t : ℕ) (ht : t ≤ L) (x : ℤ) :
    Q (2 ^ L + (2 ^ t - 1)) x = (((t + 2) * (L - t + 1) : ℕ) + x) * Q (2 ^ t - 1) x := by
  have hA : 2 ^ t - 1 < 2 ^ L := by
    have : 2 ^ t ≤ 2 ^ L := Nat.pow_le_pow_right (by norm_num) ht
    have : 1 ≤ 2 ^ t := Nat.one_le_two_pow
    omega
  have hwA := L06_wt_ones t
  have hnpos : 0 < 2 ^ L + (2 ^ t - 1) := by positivity
  have hlog := L08_log L _ hA
  have hsub : 2 ^ L + (2 ^ t - 1) - 2 ^ Nat.log 2 (2 ^ L + (2 ^ t - 1)) = 2 ^ t - 1 := by
    rw [hlog]; omega
  have hb1 := b1_ones L t ht
  have hb2 := L09_b2_ones t
  have hwn := wt_top L _ hA
  generalize hAg : 2 ^ t - 1 = A at *
  rw [hwA] at hwn
  have hterm : ∀ e ∈ Finset.range (t + 2),
      x ^ e * (P (2 ^ L + A) (t + 1 + 2 - e) : ℤ) =
        (((t + 2) * (L - t + 1) : ℕ) : ℤ) * (x ^ e * (P A (t + 2 - e) : ℤ)) +
          x ^ e * (P A (t + 3 - e) : ℤ) := by
    intro e he
    rw [Finset.mem_range] at he
    rw [L04_P_step _ _ hnpos (by omega), hsub, hlog, hb1, hb2, hwA,
      show t + 1 + 2 - e - 1 = t + 2 - e by omega, show t + 1 + 2 - e = t + 3 - e by omega]
    push_cast; ring
  have hL : ∑ e ∈ Finset.range (t + 2), x ^ e * (P A (t + 3 - e) : ℤ) =
      ∑ e ∈ Finset.range (t + 1), x ^ (e + 1) * (P A (t + 2 - e) : ℤ) := by
    rw [Finset.sum_range_succ', Nat.sub_zero, L11_P_vanish A (t + 3) (by omega)]
    simp only [Nat.cast_zero, mul_zero, add_zero]
    apply Finset.sum_congr rfl
    intro e he
    rw [show t + 3 - (e + 1) = t + 2 - e by omega]
  have hR : x * Q A x =
      ∑ e ∈ Finset.range (t + 1), x ^ (e + 1) * (P A (t + 2 - e) : ℤ) + x ^ (t + 2) := by
    rw [Q_eq A x, hwA, Finset.mul_sum, Finset.sum_range_succ, show t + 2 - (t + 1) = 1 by omega,
      P_one_all]
    push_cast
    rw [show x * (x ^ (t + 1) * 1) = x ^ (t + 2) by ring]
    congr 1
    apply Finset.sum_congr rfl
    intro e _
    ring
  rw [Q_eq _ x, hwn, Finset.sum_range_succ, show t + 1 + 2 - (t + 1 + 1) = 1 by omega,
    L04_P_one _ hnpos, Finset.sum_congr rfl hterm, Finset.sum_add_distrib, ← Finset.mul_sum, hL]
  have hsplit : ∀ c : ℤ, (c + x) * Q A x = c * Q A x + x * Q A x := fun c => add_mul _ _ _
  rw [hsplit, hR, Q_eq A x, hwA]
  push_cast; ring

/-! ## Step 4: facts about A347205 -/

/-- L15. `a(2^m (2^t - 1)) = C(t+m, t)`. -/
theorem L15_a_binom (m t : ℕ) : a (2 ^ m * (2 ^ t - 1)) = (t + m).choose t := by
  sorry

/-- L16. Lemma B. -/
theorem L16_lemmaB (j z y : ℕ) (hy : y < 2 ^ z) :
    a (2 ^ (z + 1) * (2 ^ (j + 1) - 1) + y) =
      a (2 ^ (z + 1) * (2 ^ j - 1) + y) + a (2 ^ z * (2 ^ (j + 1) - 1) + y) := by
  sorry

/-- L17. Lemma A. -/
theorem L17_lemmaA (ℓ g x : ℕ) (hx : x < 2 ^ ℓ) :
    a (2 ^ (ℓ + g) + x) = a (2 ^ ℓ + x) + g * a x := by
  sorry

/-! ## Step 5: conjecture 4, generalized -/

/-- L18. The master identity `Q_n(m) = (wt n + 1)! a(2^m (2n+1))`. -/
theorem L18_master (n m : ℕ) :
    Q n (m : ℤ) = ((wt n + 1).factorial * a (2 ^ m * (2 * n + 1)) : ℕ) := by
  sorry

/-! ## Step 6: conjectures 1, 2, 4 -/

/-- L19. `Q_n(0) = T(n,1)`. -/
theorem L19_Q_eval_zero (n : ℕ) : Q n 0 = (T n 1 : ℤ) := by
  sorry

/-- L20. `Q_n(-1) = 0`. -/
theorem L20_Q_neg_one (n : ℕ) : Q n (-1) = 0 := by
  sorry

/-- L21. The alternating sum is `-Q_n(-1)`. -/
theorem L21_alt_sum (n : ℕ) :
    ∑ k ∈ Finset.Icc 1 (wt n + 2), (-1 : ℤ) ^ k * (T n k : ℤ) = -Q n (-1) := by
  sorry

/-- L22. Conjecture 4 in `ℕ` from the master identity. -/
theorem L22_conj4 (m k : ℕ) :
    ∑ i ∈ Finset.Icc 1 (wt k + 2), m ^ (i - 1) * T k i =
      (wt k + 1).factorial * A347205 (2 ^ m * (2 * k + 1)) := by
  have h := L18_master k m
  unfold Q at h
  exact_mod_cast h

/-! ## Step 7: conjecture 3 -/

/-- L23. Row sums: `Σ_j T(k,j) = (wt k + 1)! (a k + a (2k))`. -/
theorem L23_row_sum (k : ℕ) :
    ∑ j ∈ Finset.Icc 1 (wt k + 2), (T k j : ℤ) =
      ((wt k + 1).factorial * (a k + a (2 * k)) : ℕ) := by
  sorry

/-- L24. `a(2^j (2k+1)) = Σ_{i ≤ j} a(2^i k)`. -/
theorem L24_a_odd_part (j k : ℕ) :
    a (2 ^ j * (2 * k + 1)) = ∑ i ∈ Finset.range (j + 1), a (2 ^ i * k) := by
  sorry

/-- L25. Base values and recursion of `H`. -/
theorem L25_H_zero_weight (n j : ℕ) : H n j 0 = 1 := by
  sorry

theorem L25_H_zero_bits (j w : ℕ) : H 0 j (w + 1) = 0 := by
  sorry

theorem L25_H_step (n j w : ℕ) :
    H (n + 1) j (w + 1) = H n (j + 1) (w + 1) + ∑ i ∈ Finset.range (j + 1), H n i w := by
  sorry

/-- L26. Closed form of `H` for `w ≥ 1`. -/
theorem L26_H_closed (n j w : ℕ) (hw : 1 ≤ w) :
    (H n j w : ℤ) = (n.choose w * (n + j).choose w : ℕ) -
      (n.choose (w + 1) * (n + j).choose (w - 1) : ℕ) := by
  sorry

/-- L27. Identity (d). -/
theorem L27_identity_d (n w : ℕ) :
    (w + 1) * (H n 0 w + H n 1 w) = 2 * (n.choose w * (n + 2).choose w) := by
  sorry

/-- L28. Fibering the sum over `k < 2^n` by binary weight. -/
theorem L28_fiber (n : ℕ) :
    ∑ k ∈ Finset.range (2 ^ n), (wt k + 1).factorial * (a k + a (2 * k)) =
      ∑ w ∈ Finset.range (n + 1), (w + 1).factorial * (H n 0 w + H n 1 w) := by
  sorry

/-- L29. The weighted sum equals `2 ρ(n+2, n)`. -/
theorem L29_to_rho (n : ℕ) :
    ∑ w ∈ Finset.range (n + 1), (w + 1).factorial * (H n 0 w + H n 1 w) = 2 * rho (n + 2) n := by
  sorry

/-- L30. `ρ(n+2, n) = A052852(n+1)`. -/
theorem L30_rho_A052852 (n : ℕ) : (rho (n + 2) n : ℤ) = A052852 (n + 1) := by
  sorry

/-- Conjecture 3 assembled from L23, L28, L29, L30. -/
theorem conj3 (n : ℕ) :
    ∑ k ∈ Finset.range (2 ^ n), ∑ j ∈ Finset.Icc 1 (wt k + 2), (T k j : ℤ) =
      2 * A052852 (n + 1) := by
  rw [Finset.sum_congr rfl (fun k _ => L23_row_sum k), ← L30_rho_A052852]
  have h := congrArg (fun t : ℕ => (t : ℤ)) ((L28_fiber n).trans (L29_to_rho n))
  push_cast at h ⊢
  rw [h]

end OMA.A358631Proof

open OMA.S_oeis_a358631 OMA.A358631Proof in
theorem OMA.solution : type_of% @OMA.S_oeis_a358631.main := by
  refine ⟨fun n => ?_, fun n => ?_, conj3, L22_conj4⟩
  · have h1 := L18_master n 0
    rw [Nat.cast_zero, L19_Q_eval_zero] at h1
    simp only [pow_zero, one_mul] at h1
    rw [L05_a_odd] at h1
    exact_mod_cast h1
  · rw [L21_alt_sum, L20_Q_neg_one, neg_zero]
