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

/-- Hockey stick over `ℤ`: `Σ_{i ≤ j} C(n+i, r) = C(n+j+1, r+1) - C(n, r+1)`. -/
lemma g2_hockey (n r j : ℕ) :
    (∑ i ∈ Finset.range (j + 1), ((n + i).choose r : ℤ)) =
      ((n + j + 1).choose (r + 1) : ℤ) - (n.choose (r + 1) : ℤ) := by
  induction j with
  | zero =>
    rw [Finset.sum_range_one, Nat.add_zero, Nat.choose_succ_succ']
    push_cast; ring
  | succ j ih =>
    rw [Finset.sum_range_succ, ih,
      show n + (j + 1) + 1 = (n + j + 1) + 1 by ring, Nat.choose_succ_succ' (n + j + 1) r,
      show n + (j + 1) = n + j + 1 by ring]
    push_cast; ring

/-- L26. Closed form of `H` for `w ≥ 1`. -/
theorem L26_H_closed (n j w : ℕ) (hw : 1 ≤ w) :
    (H n j w : ℤ) = (n.choose w * (n + j).choose w : ℕ) -
      (n.choose (w + 1) * (n + j).choose (w - 1) : ℕ) := by
  induction n generalizing j w with
  | zero =>
    obtain ⟨w', rfl⟩ : ∃ w', w = w' + 1 := ⟨w - 1, by omega⟩
    rw [L25_H_zero_bits]
    simp
  | succ n ih =>
    obtain ⟨w', rfl⟩ : ∃ w', w = w' + 1 := ⟨w - 1, by omega⟩
    rw [L25_H_step]
    push_cast
    rw [ih (j + 1) (w' + 1) (by omega)]
    have hA1 : ((n + 1).choose (w' + 1) : ℤ) = (n.choose w' : ℤ) + (n.choose (w' + 1) : ℤ) := by
      rw [Nat.choose_succ_succ']; push_cast; ring
    have hA2 : ((n + 1).choose (w' + 1 + 1) : ℤ) =
        (n.choose (w' + 1) : ℤ) + (n.choose (w' + 1 + 1) : ℤ) := by
      rw [Nat.choose_succ_succ']; push_cast; ring
    have hidx : n + (j + 1) = n + j + 1 := by ring
    have hidx' : n + 1 + j = n + j + 1 := by ring
    rw [hidx, hidx']
    simp only [Nat.add_sub_cancel]
    rcases Nat.eq_zero_or_pos w' with rfl | hw'
    · have hs : (∑ i ∈ Finset.range (j + 1), (H n i 0 : ℤ)) = (j : ℤ) + 1 := by
        simp [L25_H_zero_weight]
      rw [hs]
      simp only [Nat.choose_zero_right, Nat.choose_one_right, Nat.zero_add] at hA1 hA2 ⊢
      push_cast at hA1 hA2 ⊢
      rw [hA2]
      push_cast
      ring
    · have hs : (∑ i ∈ Finset.range (j + 1), (H n i w' : ℤ)) =
          (n.choose w' : ℤ) * ((n + j + 1).choose (w' + 1) - n.choose (w' + 1)) -
            (n.choose (w' + 1) : ℤ) * ((n + j + 1).choose w' - n.choose w') := by
        rw [Finset.sum_congr rfl fun i _ => ih i w' hw']
        push_cast
        rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, g2_hockey n w' j]
        have := g2_hockey n (w' - 1) j
        rw [show w' - 1 + 1 = w' by omega] at this
        rw [this]
      rw [hs, hA1, hA2]
      push_cast
      ring

/-- L27. Identity (d). -/
theorem L27_identity_d (n w : ℕ) :
    (w + 1) * (H n 0 w + H n 1 w) = 2 * (n.choose w * (n + 2).choose w) := by
  rcases Nat.eq_zero_or_pos w with rfl | hw
  · rw [L25_H_zero_weight, L25_H_zero_weight]; simp
  obtain ⟨v, rfl⟩ : ∃ v, w = v + 1 := ⟨w - 1, by omega⟩
  have h0 := L26_H_closed n 0 (v + 1) (by omega)
  have h1 := L26_H_closed n 1 (v + 1) (by omega)
  simp only [Nat.add_sub_cancel, Nat.add_zero] at h0 h1
  rcases le_or_gt (v + 1) n with hvn | hvn
  · have e1 : (n.choose (v + 1) : ℚ) * (v + 1) = n.choose v * ((n : ℚ) - v) := by
      have := Nat.choose_succ_right_eq n v
      rw [← Nat.cast_sub (by omega : v ≤ n)]; exact_mod_cast this
    have e2 : (n.choose (v + 2) : ℚ) * (v + 2) = n.choose (v + 1) * ((n : ℚ) - (v + 1)) := by
      have := Nat.choose_succ_right_eq n (v + 1)
      rw [show ((n : ℚ) - (v + 1)) = ((n - (v + 1) : ℕ) : ℚ) by push_cast [Nat.cast_sub hvn]; ring]
      exact_mod_cast this
    have e3 : ((n + 1).choose (v + 1) : ℚ) = n.choose v + n.choose (v + 1) := by
      rw [Nat.choose_succ_succ']; push_cast; ring
    have e4 : ((n + 1).choose (v + 1) : ℚ) * (v + 1) = (n + 1).choose v * ((n : ℚ) + 1 - v) := by
      have := Nat.choose_succ_right_eq (n + 1) v
      rw [show ((n : ℚ) + 1 - v) = ((n + 1 - v : ℕ) : ℚ) by
        push_cast [Nat.cast_sub (by omega : v ≤ n + 1)]; ring]
      exact_mod_cast this
    have e5 : ((n + 2).choose (v + 1) : ℚ) = (n + 1).choose v + (n + 1).choose (v + 1) := by
      rw [Nat.choose_succ_succ']; push_cast; ring
    have hq : ((v + 1 + 1) * (H n 0 (v + 1) + H n 1 (v + 1)) : ℚ) =
        2 * (n.choose (v + 1) * (n + 2).choose (v + 1)) := by
      have h0' : (H n 0 (v + 1) : ℚ) = (n.choose (v + 1) : ℚ) * n.choose (v + 1) -
          n.choose (v + 1 + 1) * n.choose v := by exact_mod_cast h0
      have h1' : (H n 1 (v + 1) : ℚ) = (n.choose (v + 1) : ℚ) * (n + 1).choose (v + 1) -
          n.choose (v + 1 + 1) * (n + 1).choose v := by exact_mod_cast h1
      rw [h0', h1']
      have hv1 : ((v : ℚ) + 1) ≠ 0 := by positivity
      have hv2 : ((v : ℚ) + 2) ≠ 0 := by positivity
      have hnv : ((n : ℚ) + 1 - v) ≠ 0 := by
        have : (v : ℚ) + 1 ≤ n := by exact_mod_cast hvn
        linarith
      have q1 : (n.choose (v + 1) : ℚ) = n.choose v * ((n : ℚ) - v) / (v + 1) := by
        rw [eq_div_iff hv1]; exact e1
      have q2 : (n.choose (v + 1 + 1) : ℚ) = n.choose (v + 1) * ((n : ℚ) - (v + 1)) / (v + 2) := by
        rw [eq_div_iff hv2]; exact e2
      have q4 : ((n + 1).choose v : ℚ) = (n + 1).choose (v + 1) * (v + 1) / ((n : ℚ) + 1 - v) := by
        rw [eq_div_iff hnv]; exact e4.symm
      rw [e5, q4, e3, q2, q1]
      field_simp
      ring
    exact_mod_cast hq
  · have c1 : n.choose (v + 1) = 0 := Nat.choose_eq_zero_of_lt hvn
    have c2 : n.choose (v + 1 + 1) = 0 := Nat.choose_eq_zero_of_lt (by omega)
    rw [c1, c2] at h0 h1
    simp at h0 h1
    rw [show H n 0 (v + 1) = 0 by exact_mod_cast h0, show H n 1 (v + 1) = 0 by exact_mod_cast h1, c1]
    simp


/-- L28. Fibering the sum over `k < 2^n` by binary weight. -/
theorem L28_fiber (n : ℕ) :
    ∑ k ∈ Finset.range (2 ^ n), (wt k + 1).factorial * (a k + a (2 * k)) =
      ∑ w ∈ Finset.range (n + 1), (w + 1).factorial * (H n 0 w + H n 1 w) := by
  sorry

/-- L29. The weighted sum equals `2 ρ(n+2, n)`. -/
theorem L29_to_rho (n : ℕ) :
    ∑ w ∈ Finset.range (n + 1), (w + 1).factorial * (H n 0 w + H n 1 w) = 2 * rho (n + 2) n := by
  unfold rho
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [Nat.factorial_succ, mul_comm (w + 1), mul_assoc, L27_identity_d]
  ring

/-- Termwise form of `ρ`. -/
lemma g2_rho_succ_left (p q : ℕ) :
    rho (p + 1) (q + 1) = rho p (q + 1) + (q + 1) * rho p q := by
  unfold rho
  -- C(p+1,w) = C(p,w) + C(p,w-1); the second part reindexes to (q+1) ρ(p,q)
  have split : ∀ w ∈ Finset.range (q + 1 + 1),
      w.factorial * (p + 1).choose w * (q + 1).choose w =
        w.factorial * p.choose w * (q + 1).choose w +
          (if w = 0 then 0 else w.factorial * p.choose (w - 1) * (q + 1).choose w) := by
    intro w _
    rcases w with _ | w
    · simp
    · simp only [Nat.succ_ne_zero, if_false, Nat.add_sub_cancel, Nat.choose_succ_succ']
      ring
  rw [Finset.sum_congr rfl split, Finset.sum_add_distrib]
  congr 1
  rw [Finset.sum_range_succ', if_pos rfl, add_zero, Finset.mul_sum]
  refine Finset.sum_congr rfl fun w _ => ?_
  simp only [Nat.succ_ne_zero, if_false, Nat.add_sub_cancel]
  have hq := Nat.add_one_mul_choose_eq q w
  rw [Nat.factorial_succ]
  calc (w + 1) * w.factorial * p.choose w * (q + 1).choose (w + 1)
      = w.factorial * p.choose w * ((q + 1).choose (w + 1) * (w + 1)) := by ring
    _ = w.factorial * p.choose w * ((q + 1) * q.choose w) := by rw [← hq]
    _ = (q + 1) * (w.factorial * p.choose w * q.choose w) := by ring

lemma g2_rho_symm_terms (p q : ℕ) (hpq : q ≤ p) :
    rho p q = ∑ w ∈ Finset.range (p + 1), w.factorial * p.choose w * q.choose w := by
  unfold rho
  rw [← Finset.sum_range_add_sum_Ico _ (by omega : q + 1 ≤ p + 1)]
  rw [Finset.sum_eq_zero (s := Finset.Ico (q + 1) (p + 1)) (fun w hw => by
    rw [Nat.choose_eq_zero_of_lt (n := q) (k := w) (by have := (Finset.mem_Ico.mp hw).1; omega)]; simp), add_zero]

lemma g2_rho_comm (p q : ℕ) (hpq : q ≤ p) :
    rho p q = ∑ w ∈ Finset.range (p + 1), w.factorial * q.choose w * p.choose w := by
  rw [g2_rho_symm_terms p q hpq]
  exact Finset.sum_congr rfl fun w _ => by ring

/-- L30. `ρ(n+2, n) = A052852(n+1)`. -/
theorem L30_rho_A052852 (n : ℕ) : (rho (n + 2) n : ℤ) = A052852 (n + 1) := by
  -- the second recurrence `ρ(p+1,q+1) = ρ(p+1,q) + (p+1) ρ(p,q)` for `q + 1 ≤ p + 1`
  have hright : ∀ p q, q ≤ p →
      rho (p + 1) (q + 1) = rho (p + 1) q + (p + 1) * rho p q := by
    intro p q hqp
    -- write every ρ as a sum over range (p+2) and use the first recurrence with roles swapped
    have e1 := g2_rho_comm (p + 1) (q + 1) (by omega)
    have e2 := g2_rho_comm (p + 1) q (by omega)
    have e3 := g2_rho_comm p q hqp
    -- swapped sums are ρ-like sums in the other variable: prove the identity termwise
    rw [e1, e2, e3]
    rw [Finset.sum_range_succ (fun w => w.factorial * (q + 1).choose w * (p + 1).choose w)]
    have hsplit : ∀ w ∈ Finset.range (p + 1 + 1),
        w.factorial * (q + 1).choose w * (p + 1).choose w =
          w.factorial * q.choose w * (p + 1).choose w +
            (if w = 0 then 0 else w.factorial * q.choose (w - 1) * (p + 1).choose w) := by
      intro w _
      rcases w with _ | w
      · simp
      · simp only [Nat.succ_ne_zero, if_false, Nat.add_sub_cancel, Nat.choose_succ_succ']
        ring
    rw [← Finset.sum_range_succ (fun w => w.factorial * (q + 1).choose w * (p + 1).choose w),
      Finset.sum_congr rfl hsplit, Finset.sum_add_distrib]
    congr 1
    rw [Finset.sum_range_succ', if_pos rfl, add_zero, Finset.mul_sum]
    refine Finset.sum_congr rfl fun w _ => ?_
    simp only [Nat.succ_ne_zero, if_false, Nat.add_sub_cancel]
    have hp := Nat.add_one_mul_choose_eq p w
    rw [Nat.factorial_succ]
    calc (w + 1) * w.factorial * q.choose w * (p + 1).choose (w + 1)
        = w.factorial * q.choose w * ((p + 1).choose (w + 1) * (w + 1)) := by ring
      _ = w.factorial * q.choose w * ((p + 1) * p.choose w) := by rw [← hp]
      _ = (p + 1) * (w.factorial * q.choose w * p.choose w) := by ring
  have hX : ∀ n, rho (n + 3) (n + 1) = rho (n + 2) (n + 1) + (n + 1) * rho (n + 2) n :=
    fun n => g2_rho_succ_left (n + 2) n
  have hY : ∀ n, rho (n + 2) (n + 1) = rho (n + 2) n + (n + 2) * rho (n + 1) n :=
    fun n => hright (n + 1) n (by omega)
  have hrec : ∀ n, (rho (n + 4) (n + 2) : ℤ) =
      (2 * (n : ℤ) + 6) * rho (n + 3) (n + 1) - ((n : ℤ) + 1) * (n + 3) * rho (n + 2) n := by
    intro n
    have a1 := hX (n + 1)
    have a2 := hY (n + 1)
    have a3 := hX n
    have a1' : (rho (n + 4) (n + 2) : ℤ) = rho (n + 3) (n + 2) + ((n : ℤ) + 2) * rho (n + 3) (n + 1) := by
      exact_mod_cast a1
    have a2' : (rho (n + 3) (n + 2) : ℤ) = rho (n + 3) (n + 1) + ((n : ℤ) + 3) * rho (n + 2) (n + 1) := by
      exact_mod_cast a2
    have a3' : (rho (n + 3) (n + 1) : ℤ) = rho (n + 2) (n + 1) + ((n : ℤ) + 1) * rho (n + 2) n := by
      exact_mod_cast a3
    linear_combination a1' + a2' - ((n : ℤ) + 3) * a3'
  have h0 : rho 2 0 = 1 := by decide
  have h1 : rho 3 1 = 4 := by decide
  have main : ∀ n, (rho (n + 2) n : ℤ) = A052852 (n + 1) ∧
      (rho (n + 3) (n + 1) : ℤ) = A052852 (n + 2) := by
    intro n
    induction n with
    | zero => exact ⟨by rw [h0]; rfl, by rw [h1]; rfl⟩
    | succ n ih =>
      refine ⟨ih.2, ?_⟩
      have e : (rho (n + 1 + 3) (n + 1 + 1) : ℤ) = rho (n + 4) (n + 2) := by ring_nf
      have hA : A052852 (n + 1 + 2) = (2 * ((n + 1 : ℕ) : ℤ) + 4) * A052852 (n + 2) -
          (((n + 1 : ℕ) : ℤ) ^ 2 + 2 * ((n + 1 : ℕ) : ℤ)) * A052852 (n + 1) := by
        conv_lhs => rw [A052852]
      rw [e, hrec n, ih.1, ih.2, hA]
      push_cast
      ring
  exact (main n).1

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
