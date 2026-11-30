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
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  · unfold wt
    rw [Nat.digits_def' (by norm_num) (by omega)]
    simp [Nat.mul_mod_right, Nat.mul_div_cancel_left k (by norm_num : 0 < 2)]

theorem L06_wt_double_add_one (k : ℕ) : wt (2 * k + 1) = wt k + 1 := by
  unfold wt
  rw [Nat.digits_def' (by norm_num) (by omega)]
  have h1 : (2 * k + 1) % 2 = 1 := by omega
  have h2 : (2 * k + 1) / 2 = k := by omega
  rw [h1, h2, List.sum_cons]; ring

theorem L06_wt_concat (s M y : ℕ) (hy : y < 2 ^ s) : wt (2 ^ s * M + y) = wt M + wt y := by
  induction s generalizing y with
  | zero =>
    have : y = 0 := by simpa using hy
    subst this; simp [wt]
  | succ s ih =>
    rcases Nat.even_or_odd' y with ⟨y', rfl | rfl⟩
    · have hy' : y' < 2 ^ s := by rw [pow_succ] at hy; omega
      have : 2 ^ (s + 1) * M + 2 * y' = 2 * (2 ^ s * M + y') := by rw [pow_succ]; ring
      rw [this, L06_wt_double, L06_wt_double, ih y' hy']
    · have hy' : y' < 2 ^ s := by rw [pow_succ] at hy; omega
      have : 2 ^ (s + 1) * M + (2 * y' + 1) = 2 * (2 ^ s * M + y') + 1 := by rw [pow_succ]; ring
      rw [this, L06_wt_double_add_one, L06_wt_double_add_one, ih y' hy']; ring

theorem L06_wt_ones (t : ℕ) : wt (2 ^ t - 1) = t := by
  induction t with
  | zero => simp [wt]
  | succ t ih =>
    have h : 2 ^ (t + 1) - 1 = 2 * (2 ^ t - 1) + 1 := by
      have := Nat.one_le_two_pow (n := t); rw [pow_succ]; omega
    rw [h, L06_wt_double_add_one, ih]

/-- L07. Dichotomy: all-ones or generic. -/
theorem L07_dichotomy (A : ℕ) :
    (∃ t, A = 2 ^ t - 1) ∨
      ∃ l z y, z < l ∧ y < 2 ^ z ∧ A = 2 ^ (l + 1) - 2 ^ (z + 1) + y := by
  induction A using Nat.strong_induction_on with
  | _ A ih =>
    rcases Nat.eq_zero_or_pos A with rfl | hA
    · exact Or.inl ⟨0, by simp⟩
    rcases Nat.even_or_odd' A with ⟨A', rfl | rfl⟩
    · have hA' : 0 < A' := by omega
      rcases ih A' (by omega) with ⟨t, ht⟩ | ⟨l, z, y, hz, hy, he⟩
      · have ht1 : 1 ≤ t := by
          rcases Nat.eq_zero_or_pos t with rfl | h
          · simp at ht; omega
          · exact h
        refine Or.inr ⟨t, 0, 0, ht1, by simp, ?_⟩
        have := Nat.one_le_two_pow (n := t)
        rw [ht, pow_succ]; simp; omega
      · refine Or.inr ⟨l + 1, z + 1, 2 * y, by omega, by rw [pow_succ]; omega, ?_⟩
        have h1 : 2 ^ (z + 1) ≤ 2 ^ (l + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
        rw [he, pow_succ 2 (l + 1), pow_succ 2 (z + 1)]; omega
    · rcases ih A' (by omega) with ⟨t, ht⟩ | ⟨l, z, y, hz, hy, he⟩
      · refine Or.inl ⟨t + 1, ?_⟩
        have := Nat.one_le_two_pow (n := t)
        rw [ht, pow_succ]; omega
      · refine Or.inr ⟨l + 1, z + 1, 2 * y + 1, by omega, by rw [pow_succ]; omega, ?_⟩
        have h1 : 2 ^ (z + 1) ≤ 2 ^ (l + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
        rw [he, pow_succ 2 (l + 1), pow_succ 2 (z + 1)]; omega

/-- L08. Leading-bit normal form of `n = 2^L + A`. -/
theorem L08_log (L A : ℕ) (hA : A < 2 ^ L) : Nat.log 2 (2 ^ L + A) = L := by
  apply Nat.log_eq_of_pow_le_of_lt_pow
  · omega
  · rw [pow_succ]; omega

theorem L08_b1 (L A : ℕ) (hA : A < 2 ^ L) :
    b1 (2 ^ L + A) = if A = 0 then 0 else Nat.log 2 A + 1 := by
  unfold b1
  rw [L08_log L A hA, Nat.add_sub_cancel_left]
  by_cases h : A = 0
  · simp [h]
  · rw [if_pos ⟨by positivity, by omega⟩, if_neg h]

/-- L09. `b2` on all-ones numbers. -/
theorem L09_b2_ones (t : ℕ) : b2 (2 ^ t - 1) = 2 ^ t - 1 := by
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · simp [b2]
  obtain ⟨s, rfl⟩ : ∃ s, t = s + 1 := ⟨t - 1, by omega⟩
  have hs := Nat.one_le_two_pow (n := s)
  have hn : 2 ^ (s + 1) - 1 = 2 ^ s + (2 ^ s - 1) := by rw [pow_succ]; omega
  have hlog : Nat.log 2 (2 ^ (s + 1) - 1) = s := by
    rw [hn]; exact L08_log s _ (by omega)
  have harg : 3 * 2 ^ s - (2 ^ (s + 1) - 1) - 1 = 2 ^ s + 0 := by rw [pow_succ]; omega
  unfold b2
  rw [if_pos (by rw [pow_succ]; omega), hlog, harg, L08_b1 s 0 (by positivity)]
  simp

/-- L10. `b2` and `log` on generic numbers. -/
theorem L10_generic (l z y : ℕ) (hz : z < l) (hy : y < 2 ^ z) :
    Nat.log 2 (2 ^ (l + 1) - 2 ^ (z + 1) + y) = l ∧
      b2 (2 ^ (l + 1) - 2 ^ (z + 1) + y) = 2 ^ (l + 1) - 2 ^ (z + 1) + y + 2 ^ z := by
  have hzl : 2 ^ (z + 1) ≤ 2 ^ l := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hl1 : 2 ^ (l + 1) = 2 * 2 ^ l := by rw [pow_succ]; ring
  have hz1 : 2 ^ (z + 1) = 2 * 2 ^ z := by rw [pow_succ]; ring
  have hzpos := Nat.one_le_two_pow (n := z)
  have hn : 2 ^ (l + 1) - 2 ^ (z + 1) + y = 2 ^ l + (2 ^ l - 2 ^ (z + 1) + y) := by omega
  have hlog : Nat.log 2 (2 ^ (l + 1) - 2 ^ (z + 1) + y) = l := by
    rw [hn]; exact L08_log l _ (by omega)
  refine ⟨hlog, ?_⟩
  set r := 2 ^ (z + 1) - 1 - y with hr
  have harg : 3 * 2 ^ l - (2 ^ (l + 1) - 2 ^ (z + 1) + y) - 1 = 2 ^ l + r := by omega
  have hrlt : r < 2 ^ l := by omega
  have hr0 : r ≠ 0 := by omega
  have hrlog : Nat.log 2 r = z := by
    apply Nat.log_eq_of_pow_le_of_lt_pow <;> omega
  unfold b2
  rw [if_pos (by omega), hlog, harg, L08_b1 l r hrlt, if_neg hr0, hrlog,
    if_pos (by omega), Nat.add_sub_cancel]

/-! ## Step 2: vanishing -/

/-- L11. `P(n,k) = 0` for `k ≥ wt n + 3`. -/
theorem L11_P_vanish (n k : ℕ) (hk : wt n + 3 ≤ k) : P n k = 0 := by
  sorry

/-! ## Step 3: row polynomial recursion -/

/-- L12. `Q_0 = 1 + x`. -/
theorem L12_Q_zero (x : ℤ) : Q 0 x = 1 + x := by
  sorry

/-- L13. Generic case: `Q_n = c Q_A + Q_{b2 A}` with `c = (wt A + 2)(L - l)`. -/
theorem L13_Q_generic (L l z y : ℕ) (hz : z < l) (hy : y < 2 ^ z)
    (hA : 2 ^ (l + 1) - 2 ^ (z + 1) + y < 2 ^ L) (x : ℤ) :
    Q (2 ^ L + (2 ^ (l + 1) - 2 ^ (z + 1) + y)) x =
      ((wt (2 ^ (l + 1) - 2 ^ (z + 1) + y) + 2) * (L - l) : ℕ) *
          Q (2 ^ (l + 1) - 2 ^ (z + 1) + y) x +
        Q (2 ^ (l + 1) - 2 ^ (z + 1) + y + 2 ^ z) x := by
  sorry

/-- L14. All-ones case: `Q_n = (c + x) Q_A` with `c = (t+2)(L-t+1)`. -/
theorem L14_Q_ones (L t : ℕ) (ht : t ≤ L) (x : ℤ) :
    Q (2 ^ L + (2 ^ t - 1)) x = (((t + 2) * (L - t + 1) : ℕ) + x) * Q (2 ^ t - 1) x := by
  sorry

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
