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

/-- Helper for L01 and L03 (stated before L01 so that L01 can use it). -/
theorem bounds_aux (n : ℕ) (hn : 0 < n) :
    n - 2 ^ Nat.log 2 n < n ∧ b2 (n - 2 ^ Nat.log 2 n) < n := by
  have hn0 : n ≠ 0 := by omega
  set L := Nat.log 2 n with hL
  have hpow : 2 ^ L ≤ n := Nat.pow_log_le_self 2 hn0
  have hlt : n < 2 ^ (L + 1) := Nat.lt_pow_succ_log_self (by norm_num) n
  have hpos : 0 < 2 ^ L := pow_pos (by norm_num) L
  refine ⟨by omega, ?_⟩
  set A := n - 2 ^ L with hAdef
  have hAlt : A < 2 ^ L := by rw [pow_succ] at hlt; omega
  unfold b2
  by_cases hA0 : A = 0
  · rw [hA0]; simp; omega
  rw [if_pos (Nat.pos_of_ne_zero hA0)]
  set l := Nat.log 2 A with hl
  have hlA : 2 ^ l ≤ A := Nat.pow_log_le_self 2 hA0
  have hlL : l < L := Nat.log_lt_of_lt_pow hA0 hAlt
  have h2l : 2 ^ (l + 1) ≤ 2 ^ L := Nat.pow_le_pow_right (by norm_num) hlL
  set B := 3 * 2 ^ l - A - 1 with hB
  have hpl : 0 < 2 ^ l := pow_pos (by norm_num) l
  have hBlt : B < 2 ^ (l + 1) := by rw [pow_succ]; omega
  split_ifs with hb
  · -- 2^(b1 B - 1) ≤ B < 2^L
    have key : 2 ^ (b1 B - 1) ≤ B := by
      unfold b1 at hb ⊢
      split_ifs at hb ⊢ with hc
      · simp only [Nat.add_sub_cancel]
        exact le_trans (Nat.pow_log_le_self 2 (show B - 2 ^ Nat.log 2 B ≠ 0 by omega)) (Nat.sub_le _ _)
      · simp at hb
    omega
  · omega

/-- L01. Fuel independence of `Pf`. -/
theorem L01_Pf_fuel (f n k : ℕ) (h : n < f) : Pf f n k = P n k := by
  have key : ∀ m, ∀ F G kk, m < F → m < G → Pf F m kk = Pf G m kk := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      intro F G kk hF hG
      obtain ⟨F', rfl⟩ : ∃ F', F = F' + 1 := ⟨F - 1, by omega⟩
      obtain ⟨G', rfl⟩ : ∃ G', G = G' + 1 := ⟨G - 1, by omega⟩
      simp only [Pf]
      by_cases h0 : m = 0 ∨ kk = 1
      · rw [if_pos h0, if_pos h0]
      · rw [if_neg h0, if_neg h0]
        have hm : 0 < m := by omega
        obtain ⟨h1, h2⟩ := bounds_aux m hm
        rw [ih _ h1 F' G' (kk - 1) (by omega) (by omega), ih _ h2 F' G' kk (by omega) (by omega)]
  exact key n f (n + 1) k h (by omega)

/-- L02. Fuel independence of `af`. -/
theorem L02_af_fuel (f n : ℕ) (h : n < f) : af f n = A347205 n := by
  have key : ∀ m, ∀ F G, m < F → m < G → af F m = af G m := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      intro F G hF hG
      obtain ⟨F', rfl⟩ : ∃ F', F = F' + 1 := ⟨F - 1, by omega⟩
      obtain ⟨G', rfl⟩ : ∃ G', G = G' + 1 := ⟨G - 1, by omega⟩
      simp only [af]
      by_cases h0 : m = 0
      · rw [if_pos h0, if_pos h0]
      rw [if_neg h0, if_neg h0]
      by_cases h1 : m % 2 = 1
      · rw [if_pos h1, if_pos h1, ih (m / 2) (by omega) F' G' (by omega) (by omega)]
      · have hs : m / 2 - 2 ^ padicValNat 2 (m / 2) ≤ m / 2 := Nat.sub_le _ _
        rw [if_neg h1, if_neg h1, ih (m / 2) (by omega) F' G' (by omega) (by omega),
          ih (m / 2 - 2 ^ padicValNat 2 (m / 2)) (by omega) F' G' (by omega) (by omega)]
  exact key n f (n + 1) h (by omega)

/-- L03. Both recursive arguments of `P` are smaller. -/
theorem L03_bounds (n : ℕ) (hn : 0 < n) :
    n - 2 ^ Nat.log 2 n < n ∧ b2 (n - 2 ^ Nat.log 2 n) < n :=
  bounds_aux n hn

/-- L04. Unfolding of `P`. -/
theorem L04_P_zero (k : ℕ) : P 0 k = if k < 3 then 1 else 0 := by
  simp [P, Pf]

theorem L04_P_one (n : ℕ) (hn : 0 < n) : P n 1 = 1 := by
  rw [show P n 1 = Pf (n + 1) n 1 from rfl, Pf]
  simp [Nat.pos_iff_ne_zero.mp hn, hn]

theorem L04_P_step (n k : ℕ) (hn : 0 < n) (hk : k ≠ 1) :
    P n k = (wt (n - 2 ^ Nat.log 2 n) + 2) * P (n - 2 ^ Nat.log 2 n) (k - 1) *
        (Nat.log 2 n - b1 n + 1) + P (b2 (n - 2 ^ Nat.log 2 n)) k := by
  obtain ⟨h1, h2⟩ := bounds_aux n hn
  rw [show P n k = Pf (n + 1) n k from rfl, Pf, if_neg (by omega), L01_Pf_fuel n _ _ h1,
    L01_Pf_fuel n _ _ h2]

/-- L05. The A347205 recursion. -/
theorem L05_a_zero : a 0 = 1 := by
  simp [a, A347205, af]

theorem L05_a_odd (k : ℕ) : a (2 * k + 1) = a k := by
  rw [show a (2 * k + 1) = af (2 * k + 1 + 1) (2 * k + 1) from rfl, af, if_neg (by omega),
    if_pos (by omega), show (2 * k + 1) / 2 = k by omega]
  exact L02_af_fuel _ _ (by omega)

theorem L05_a_even (h : ℕ) (hh : 0 < h) : a (2 * h) = a h + a (h - 2 ^ padicValNat 2 h) := by
  have hs : h - 2 ^ padicValNat 2 h ≤ h := Nat.sub_le _ _
  rw [show a (2 * h) = af (2 * h + 1) (2 * h) from rfl, af, if_neg (by omega), if_neg (by omega),
    show 2 * h / 2 = h by omega, L02_af_fuel _ _ (by omega), L02_af_fuel _ _ (by omega)]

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
