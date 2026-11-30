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


/-! ## Group G1 helpers -/

theorem G1_wt_eq_zero (k : ℕ) (h : wt k = 0) : k = 0 := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    rcases Nat.even_or_odd' k with ⟨q, rfl | rfl⟩
    · rcases Nat.eq_zero_or_pos q with rfl | hq
      · rfl
      · rw [L06_wt_double] at h
        have := ih q (by omega) h
        omega
    · rw [L06_wt_double_add_one] at h
      omega

theorem G1_wt_le_of_lt (k n : ℕ) (hk : k < 2 ^ n) : wt k ≤ n := by
  induction n generalizing k with
  | zero =>
    have : k = 0 := by simpa using hk
    subst this; simp [wt]
  | succ n ih =>
    rcases Nat.even_or_odd' k with ⟨q, rfl | rfl⟩
    · rw [L06_wt_double]
      have := ih q (by rw [pow_succ] at hk; omega)
      omega
    · rw [L06_wt_double_add_one]
      have := ih q (by rw [pow_succ] at hk; omega)
      omega

theorem G1_sum_range_two_mul {M : Type*} [AddCommMonoid M] (f : ℕ → M) (m : ℕ) :
    ∑ k ∈ Finset.range (2 * m), f k = ∑ k ∈ Finset.range m, (f (2 * k) + f (2 * k + 1)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show 2 * (m + 1) = 2 * m + 1 + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ, ih,
      Finset.sum_range_succ, add_assoc]

/-! ## Step 7: conjecture 3 -/

/-- L23. Row sums: `Σ_j T(k,j) = (wt k + 1)! (a k + a (2k))`. -/
theorem L23_row_sum (k : ℕ) :
    ∑ j ∈ Finset.Icc 1 (wt k + 2), (T k j : ℤ) =
      ((wt k + 1).factorial * (a k + a (2 * k)) : ℕ) := by
  have h := L18_master k 1
  have h2 : a (2 ^ 1 * (2 * k + 1)) = a k + a (2 * k) := by
    rw [pow_one, L05_a_even _ (by omega), padicValNat.eq_zero_of_not_dvd (by omega), L05_a_odd]
    simp
  rw [h2] at h
  unfold Q at h
  simpa using h

/-- L24. `a(2^j (2k+1)) = Σ_{i ≤ j} a(2^i k)`. -/
theorem L24_a_odd_part (j k : ℕ) :
    a (2 ^ j * (2 * k + 1)) = ∑ i ∈ Finset.range (j + 1), a (2 ^ i * k) := by
  induction j with
  | zero => simp [L05_a_odd]
  | succ j ih =>
    have hpos : 0 < 2 ^ j * (2 * k + 1) := by positivity
    have hv : padicValNat 2 (2 ^ j * (2 * k + 1)) = j := by
      rw [padicValNat.mul (by positivity) (by omega), padicValNat.prime_pow,
        padicValNat.eq_zero_of_not_dvd (by omega)]
      simp
    have e1 : 2 ^ (j + 1) * (2 * k + 1) = 2 * (2 ^ j * (2 * k + 1)) := by ring
    have e2 : 2 ^ j * (2 * k + 1) - 2 ^ j = 2 ^ (j + 1) * k := by
      have : 2 ^ j * (2 * k + 1) = 2 ^ (j + 1) * k + 2 ^ j := by ring
      omega
    rw [e1, L05_a_even _ hpos, hv, e2, ih, Finset.sum_range_succ _ (j + 1)]

/-- L25. Base values and recursion of `H`. -/
theorem L25_H_zero_weight (n j : ℕ) : H n j 0 = 1 := by
  unfold H
  have hz : ∀ k, wt k = 0 → k = 0 := G1_wt_eq_zero
  have : (Finset.range (2 ^ n)).filter (fun k => wt k = 0) = {0} := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
    constructor
    · rintro ⟨-, h⟩; exact hz k h
    · rintro rfl; exact ⟨by positivity, by simp [wt]⟩
  rw [this, Finset.sum_singleton, mul_zero, L05_a_zero]

theorem L25_H_zero_bits (j w : ℕ) : H 0 j (w + 1) = 0 := by
  unfold H
  apply Finset.sum_eq_zero
  intro k hk
  simp only [Finset.mem_filter, Finset.mem_range, pow_zero] at hk
  obtain ⟨hk1, hk2⟩ := hk
  have : k = 0 := by omega
  subst this
  simp [wt] at hk2

theorem L25_H_step (n j w : ℕ) :
    H (n + 1) j (w + 1) = H n (j + 1) (w + 1) + ∑ i ∈ Finset.range (j + 1), H n i w := by
  unfold H
  simp only [Finset.sum_filter]
  rw [pow_succ, mul_comm (2 ^ n) 2, G1_sum_range_two_mul]
  rw [Finset.sum_add_distrib]
  congr 1
  · apply Finset.sum_congr rfl
    intro k _
    rw [L06_wt_double, pow_succ, mul_assoc, mul_comm 2 k]
  · rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro k _
    rw [L06_wt_double_add_one, L24_a_odd_part]
    simp only [add_left_inj]
    split_ifs <;> simp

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
  have hmaps : ∀ k ∈ Finset.range (2 ^ n), wt k ∈ Finset.range (n + 1) := by
    intro k hk
    simp only [Finset.mem_range] at hk ⊢
    have := G1_wt_le_of_lt k n hk
    omega
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  apply Finset.sum_congr rfl
  intro w _
  unfold H
  rw [← Finset.sum_add_distrib, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k hk
  simp only [Finset.mem_filter] at hk
  rw [hk.2]
  simp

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
