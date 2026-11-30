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

/-- Helper for L15: `a(2^t - 1) = 1`. -/
theorem L15h_ones (t : ℕ) : a (2 ^ t - 1) = 1 := by
  induction t with
  | zero => simpa using L05_a_zero
  | succ t ih =>
    have h1 := Nat.one_le_two_pow (n := t)
    have e : 2 ^ (t + 1) - 1 = 2 * (2 ^ t - 1) + 1 := by rw [pow_succ]; omega
    rw [e, L05_a_odd, ih]

/-- Helper: odd form of `2^(t+1) - 1`. -/
theorem L15h_odd (t : ℕ) : 2 ^ (t + 1) - 1 = 2 * (2 ^ t - 1) + 1 := by
  have h1 := Nat.one_le_two_pow (n := t)
  rw [pow_succ]; omega

/-- L15. `a(2^m (2^t - 1)) = C(t+m, t)`. -/
theorem L15_a_binom (m t : ℕ) : a (2 ^ m * (2 ^ t - 1)) = (t + m).choose t := by
  induction t generalizing m with
  | zero => simpa using L05_a_zero
  | succ t iht =>
    induction m with
    | zero => simpa using L15h_ones (t + 1)
    | succ m ihm =>
      have hodd := L15h_odd t
      have hpos : 0 < 2 ^ m * (2 ^ (t + 1) - 1) := by
        rw [hodd]; positivity
      have e1 : 2 ^ (m + 1) * (2 ^ (t + 1) - 1) = 2 * (2 ^ m * (2 ^ (t + 1) - 1)) := by
        rw [pow_succ]; ring
      have hv : padicValNat 2 (2 ^ m * (2 ^ (t + 1) - 1)) = m := by
        rw [padicValNat.mul (by positivity) (by omega), padicValNat.prime_pow,
          padicValNat.eq_zero_of_not_dvd (by omega), add_zero]
      have e2 : 2 ^ m * (2 ^ (t + 1) - 1) - 2 ^ m = 2 ^ (m + 1) * (2 ^ t - 1) := by
        rw [hodd, mul_add, mul_one, Nat.add_sub_cancel, pow_succ]; ring
      rw [e1, L05_a_even _ hpos, hv, ihm, e2, iht (m + 1),
        show t + 1 + (m + 1) = (t + m + 1) + 1 by ring, Nat.choose_succ_succ,
        show t + 1 + m = t + m + 1 by ring, show t + (m + 1) = t + m + 1 by ring]
      ring

/-- Helper for L16: `v(2^s M + y) = v(y)` for `0 < y < 2^s`. -/
theorem L16h_v (s M y : ℕ) (h0 : 0 < y) (hy : y < 2 ^ s) :
    padicValNat 2 (2 ^ s * M + y) = padicValNat 2 y := by
  induction s generalizing y with
  | zero => simp at hy; omega
  | succ s ih =>
    rcases Nat.even_or_odd' y with ⟨y', rfl | rfl⟩
    · have hy0 : 0 < y' := by omega
      have hy' : y' < 2 ^ s := by rw [pow_succ] at hy; omega
      have e : 2 ^ (s + 1) * M + 2 * y' = 2 * (2 ^ s * M + y') := by rw [pow_succ]; ring
      rw [e, padicValNat.mul two_ne_zero (by omega), padicValNat.mul two_ne_zero (by omega),
        ih y' hy0 hy']
    · have e : 2 ^ (s + 1) * M + (2 * y' + 1) = 2 * (2 ^ s * M + y') + 1 := by
        rw [pow_succ]; ring
      rw [e, padicValNat.eq_zero_of_not_dvd (by omega),
        padicValNat.eq_zero_of_not_dvd (by omega)]

/-- Helper for L16: the even step of the recursion below a block of `s` low bits. -/
theorem L16h_even (s M y : ℕ) (h0 : 0 < y) (hy : y < 2 ^ s) :
    a (2 * (2 ^ s * M + y)) = a (2 ^ s * M + y) + a (2 ^ s * M + (y - 2 ^ padicValNat 2 y)) := by
  rw [L05_a_even _ (by omega), L16h_v s M y h0 hy]
  have : 2 ^ padicValNat 2 y ≤ y := Nat.le_of_dvd h0 pow_padicValNat_dvd
  congr 2
  omega

/-- Helper for L16: the case `y = 0`. -/
theorem L16h_zero (j z : ℕ) :
    a (2 ^ (z + 1) * (2 ^ (j + 1) - 1)) =
      a (2 ^ (z + 1) * (2 ^ j - 1)) + a (2 ^ z * (2 ^ (j + 1) - 1)) := by
  rw [L15_a_binom, L15_a_binom, L15_a_binom,
    show j + 1 + (z + 1) = (j + z + 1) + 1 by ring, Nat.choose_succ_succ,
    show j + (z + 1) = j + z + 1 by ring, show j + 1 + z = j + z + 1 by ring]

/-- L16. Lemma B. -/
theorem L16_lemmaB (j z y : ℕ) (hy : y < 2 ^ z) :
    a (2 ^ (z + 1) * (2 ^ (j + 1) - 1) + y) =
      a (2 ^ (z + 1) * (2 ^ j - 1) + y) + a (2 ^ z * (2 ^ (j + 1) - 1) + y) := by
  induction z generalizing y with
  | zero =>
    obtain rfl : y = 0 := by simpa using hy
    simpa using L16h_zero j 0
  | succ z ih =>
    rcases Nat.even_or_odd' y with ⟨y', rfl | rfl⟩
    · by_cases hy0 : y' = 0
      · subst hy0
        simpa using L16h_zero j (z + 1)
      · have hy' : y' < 2 ^ z := by rw [pow_succ] at hy; omega
        have hy'' : y' < 2 ^ (z + 1) := by rw [pow_succ]; omega
        have hp : 0 < y' := by omega
        have r1 : 2 ^ (z + 1 + 1) * (2 ^ (j + 1) - 1) + 2 * y' =
            2 * (2 ^ (z + 1) * (2 ^ (j + 1) - 1) + y') := by rw [pow_succ 2 (z + 1)]; ring
        have r2 : 2 ^ (z + 1 + 1) * (2 ^ j - 1) + 2 * y' =
            2 * (2 ^ (z + 1) * (2 ^ j - 1) + y') := by rw [pow_succ 2 (z + 1)]; ring
        have r3 : 2 ^ (z + 1) * (2 ^ (j + 1) - 1) + 2 * y' =
            2 * (2 ^ z * (2 ^ (j + 1) - 1) + y') := by rw [pow_succ 2 z]; ring
        rw [r1, r2, r3, L16h_even (z + 1) _ y' hp hy'', L16h_even (z + 1) _ y' hp hy'',
          L16h_even z _ y' hp hy', ih y' hy', ih (y' - 2 ^ padicValNat 2 y') (lt_of_le_of_lt (Nat.sub_le _ _) hy')]
        ring
    · have hy' : y' < 2 ^ z := by rw [pow_succ] at hy; omega
      have r1 : 2 ^ (z + 1 + 1) * (2 ^ (j + 1) - 1) + (2 * y' + 1) =
          2 * (2 ^ (z + 1) * (2 ^ (j + 1) - 1) + y') + 1 := by rw [pow_succ 2 (z + 1)]; ring
      have r2 : 2 ^ (z + 1 + 1) * (2 ^ j - 1) + (2 * y' + 1) =
          2 * (2 ^ (z + 1) * (2 ^ j - 1) + y') + 1 := by rw [pow_succ 2 (z + 1)]; ring
      have r3 : 2 ^ (z + 1) * (2 ^ (j + 1) - 1) + (2 * y' + 1) =
          2 * (2 ^ z * (2 ^ (j + 1) - 1) + y') + 1 := by rw [pow_succ 2 z]; ring
      rw [r1, r2, r3]
      simp only [L05_a_odd]
      exact ih y' hy'

/-- L17. Lemma A. -/
theorem L17_lemmaA (ℓ g x : ℕ) (hx : x < 2 ^ ℓ) :
    a (2 ^ (ℓ + g) + x) = a (2 ^ ℓ + x) + g * a x := by
  induction g with
  | zero => simp
  | succ g ih =>
    have hx' : x < 2 ^ (ℓ + g) := lt_of_lt_of_le hx (Nat.pow_le_pow_right (by norm_num) (by omega))
    have hB := L16_lemmaB 0 (ℓ + g) x hx'
    norm_num at hB
    rw [show ℓ + (g + 1) = ℓ + g + 1 by ring, hB, ih]
    ring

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
