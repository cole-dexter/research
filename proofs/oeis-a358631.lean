import OMAStatements.S_oeis_a358631

/-!
Proof of oeis-a358631 (Kurkov's four conjectures on the triangle T(n,k) built from A347205).
Conjectures 1, 2, 4 come from the polynomial identity `Q n m = (wt n + 1)! a(2^m (2n+1))`
(Steps 0 to 6). Conjecture 3 reduces, by fibering over the binary weight, to the rook-number
sum `rho(n+2, n)`, which satisfies the A052852 recurrence by an explicit Zeilberger
certificate (Steps 7 and 8).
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

/-- L03a. For `A > 0`, `b2 A < 2^(log A + 1)`. -/
theorem L03a_b2_lt (A : ℕ) (hA : 0 < A) : b2 A < 2 ^ (Nat.log 2 A + 1) := by
  have h1 : 2 ^ Nat.log 2 A ≤ A := Nat.pow_log_le_self 2 (by omega)
  have h2 : A < 2 ^ (Nat.log 2 A + 1) := Nat.lt_pow_succ_log_self (by norm_num) A
  have h2' : A < 2 * 2 ^ Nat.log 2 A := by rw [pow_succ] at h2; omega
  obtain ⟨LA, hLA⟩ : ∃ LA, Nat.log 2 A = LA := ⟨_, rfl⟩
  rw [hLA] at h1 h2 h2' ⊢
  obtain ⟨x, hx⟩ : ∃ x, 3 * 2 ^ LA - A - 1 = x := ⟨_, rfl⟩
  have hxlo : 2 ^ LA ≤ x := by omega
  have hxhi : x < 2 * 2 ^ LA := by omega
  have hlogx : Nat.log 2 x = LA := by
    rw [Nat.log_eq_iff (Or.inr ⟨by norm_num, by omega⟩)]; exact ⟨hxlo, by rw [pow_succ]; omega⟩
  unfold b2
  rw [if_pos hA, hLA, hx]
  unfold b1
  rw [hlogx]
  by_cases hc : 0 < x ∧ 0 < x - 2 ^ LA
  · rw [if_pos hc, if_pos (by omega), Nat.add_sub_cancel]
    have hD := Nat.pow_log_le_self 2 (show x - 2 ^ LA ≠ 0 by omega)
    rw [pow_succ]; omega
  · rw [if_neg hc, if_neg (by omega)]; rw [pow_succ]; omega

/-- L03. Both recursive arguments of `P` are smaller. -/
theorem L03_bounds (n : ℕ) (hn : 0 < n) :
    n - 2 ^ Nat.log 2 n < n ∧ b2 (n - 2 ^ Nat.log 2 n) < n := by
  have h1 : 2 ^ Nat.log 2 n ≤ n := Nat.pow_log_le_self 2 (by omega)
  have h2 : n < 2 ^ (Nat.log 2 n + 1) := Nat.lt_pow_succ_log_self (by norm_num) n
  have h3 : 1 ≤ 2 ^ Nat.log 2 n := Nat.one_le_two_pow
  refine ⟨by omega, ?_⟩
  set A := n - 2 ^ Nat.log 2 n with hA
  rcases Nat.eq_zero_or_pos A with h0 | hpos
  · rw [h0]; unfold b2; simp; omega
  · have hb := L03a_b2_lt A hpos
    have hAlt : A < 2 ^ Nat.log 2 n := by rw [pow_succ] at h2; omega
    have hlog : Nat.log 2 A + 1 ≤ Nat.log 2 n := by
      have := Nat.log_lt_of_lt_pow (by omega) hAlt
      omega
    have : 2 ^ (Nat.log 2 A + 1) ≤ 2 ^ Nat.log 2 n := Nat.pow_le_pow_right (by norm_num) hlog
    omega

/-- L01a. Any two sufficient fuels agree. -/
theorem L01a (f : ℕ) : ∀ g n k, n < f → n < g → Pf f n k = Pf g n k := by
  induction f with
  | zero => intro g n k h; omega
  | succ f ih =>
    intro g n k hf hg
    obtain ⟨g, rfl⟩ : ∃ g', g = g' + 1 := ⟨g - 1, by omega⟩
    unfold Pf
    by_cases h : n = 0 ∨ k = 1
    · rw [if_pos h, if_pos h]
    · rw [if_neg h, if_neg h]
      have hn : 0 < n := by omega
      obtain ⟨b1', b2'⟩ := L03_bounds n hn
      rw [ih g _ _ (by omega) (by omega), ih g _ _ (by omega) (by omega)]

/-- L01. Fuel independence of `Pf`. -/
theorem L01_Pf_fuel (f n k : ℕ) (h : n < f) : Pf f n k = P n k :=
  L01a f (n + 1) n k h (by omega)

/-- L02a. Any two sufficient fuels agree for `af`. -/
theorem L02a (f : ℕ) : ∀ g n, n < f → n < g → af f n = af g n := by
  induction f with
  | zero => intro g n h; omega
  | succ f ih =>
    intro g n hf hg
    obtain ⟨g, rfl⟩ : ∃ g', g = g' + 1 := ⟨g - 1, by omega⟩
    unfold af
    by_cases h0 : n = 0
    · rw [if_pos h0, if_pos h0]
    · rw [if_neg h0, if_neg h0]
      have hlt : n / 2 < f := by omega
      have hlt' : n / 2 < g := by omega
      have hs := Nat.sub_le (n / 2) (2 ^ padicValNat 2 (n / 2))
      by_cases h1 : n % 2 = 1
      · rw [if_pos h1, if_pos h1, ih g _ hlt hlt']
      · rw [if_neg h1, if_neg h1, ih g _ hlt hlt',
          ih g (n / 2 - 2 ^ padicValNat 2 (n / 2)) (lt_of_le_of_lt hs hlt) (lt_of_le_of_lt hs hlt')]

/-- L02. Fuel independence of `af`. -/
theorem L02_af_fuel (f n : ℕ) (h : n < f) : af f n = A347205 n :=
  L02a f (n + 1) n h (by omega)

/-- L04. Unfolding of `P`. -/
theorem L04_P_zero (k : ℕ) : P 0 k = if k < 3 then 1 else 0 := by
  unfold P Pf; simp

theorem L04_P_one (n : ℕ) (hn : 0 < n) : P n 1 = 1 := by
  simp [P, Pf, hn.ne']

theorem L04_P_step (n k : ℕ) (hn : 0 < n) (hk : k ≠ 1) :
    P n k = (wt (n - 2 ^ Nat.log 2 n) + 2) * P (n - 2 ^ Nat.log 2 n) (k - 1) *
        (Nat.log 2 n - b1 n + 1) + P (b2 (n - 2 ^ Nat.log 2 n)) k := by
  obtain ⟨h1, h2⟩ := L03_bounds n hn
  conv_lhs => unfold P Pf
  rw [if_neg (by omega), L01_Pf_fuel _ _ _ h1, L01_Pf_fuel _ _ _ h2]

/-- L05. The A347205 recursion. -/
theorem L05_a_zero : a 0 = 1 := by
  show af 1 0 = 1; rfl

theorem L05_a_odd (k : ℕ) : a (2 * k + 1) = a k := by
  show af (2 * k + 1 + 1) (2 * k + 1) = A347205 k
  unfold af
  rw [if_neg (by omega), if_pos (by omega), show (2 * k + 1) / 2 = k by omega]
  exact L02_af_fuel _ _ (by omega)

theorem L05_a_even (h : ℕ) (hh : 0 < h) : a (2 * h) = a h + a (h - 2 ^ padicValNat 2 h) := by
  show af (2 * h + 1) (2 * h) = A347205 h + A347205 (h - 2 ^ padicValNat 2 h)
  unfold af
  rw [if_neg (by omega), if_neg (by omega), show 2 * h / 2 = h by omega]
  have hs := Nat.sub_le h (2 ^ padicValNat 2 h)
  rw [L02_af_fuel _ _ (by omega), L02_af_fuel _ _ (by omega)]

/-! ## Step 1: bit facts and the dichotomy -/

/-- L06a. `wt n = n % 2 + wt (n / 2)`. -/
theorem L06a (n : ℕ) : wt n = n % 2 + wt (n / 2) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [wt]
  · unfold wt
    rw [Nat.digits_def' (by norm_num) hn, List.sum_cons]

/-- L06. Binary weight facts. -/
theorem L06_wt_double (k : ℕ) : wt (2 * k) = wt k := by
  rw [L06a]; rw [show 2 * k % 2 = 0 by omega, show 2 * k / 2 = k by omega]; ring

theorem L06_wt_double_add_one (k : ℕ) : wt (2 * k + 1) = wt k + 1 := by
  rw [L06a]; rw [show (2 * k + 1) % 2 = 1 by omega, show (2 * k + 1) / 2 = k by omega]; ring

theorem L06_wt_concat (s M y : ℕ) (hy : y < 2 ^ s) : wt (2 ^ s * M + y) = wt M + wt y := by
  induction s generalizing y with
  | zero =>
    obtain rfl : y = 0 := by simpa using hy
    simp [wt]
  | succ s ih =>
    rw [L06a, L06a y]
    have h1 : (2 ^ (s + 1) * M + y) % 2 = y % 2 := by
      rw [pow_succ, show 2 ^ s * 2 * M + y = y + 2 * (2 ^ s * M) by ring, Nat.add_mul_mod_self_left]
    have h2 : (2 ^ (s + 1) * M + y) / 2 = 2 ^ s * M + y / 2 := by
      rw [pow_succ, show 2 ^ s * 2 * M + y = y + 2 * (2 ^ s * M) by ring]; omega
    have h3 : y / 2 < 2 ^ s := by rw [pow_succ] at hy; omega
    rw [h1, h2, ih _ h3]; ring

theorem L06_wt_ones (t : ℕ) : wt (2 ^ t - 1) = t := by
  induction t with
  | zero => simp [wt]
  | succ t ih =>
    have : 2 ^ (t + 1) - 1 = 2 * (2 ^ t - 1) + 1 := by
      rw [pow_succ]; have := Nat.one_le_two_pow (n := t); omega
    rw [this, L06_wt_double_add_one, ih]

/-- L07. Dichotomy: all-ones or generic. -/
theorem L07_dichotomy (A : ℕ) :
    (∃ t, A = 2 ^ t - 1) ∨
      ∃ l z y, z < l ∧ y < 2 ^ z ∧ A = 2 ^ (l + 1) - 2 ^ (z + 1) + y := by
  induction A using Nat.strong_induction_on with
  | _ A ih =>
  rcases Nat.eq_zero_or_pos A with rfl | hA
  · left; exact ⟨0, by simp⟩
  · have hlt : A / 2 < A := by omega
    rcases Nat.even_or_odd A with ⟨B, hB⟩ | ⟨B, hB⟩
    · have hB' : A = 2 * B := by omega
      rcases ih (A / 2) hlt with ⟨t, ht⟩ | ⟨l, z, y, hz, hy, he⟩
      · right
        have ht1 : 1 ≤ t := by
          by_contra h0; push_neg at h0
          obtain rfl : t = 0 := by omega
          simp at ht; omega
        refine ⟨t, 0, 0, by omega, by norm_num, ?_⟩
        have h1 : 1 ≤ 2 ^ t := Nat.one_le_two_pow
        rw [pow_succ]; simp; omega
      · right
        refine ⟨l + 1, z + 1, 2 * y, by omega, by rw [pow_succ]; omega, ?_⟩
        have h1 : 2 ^ (z + 1) ≤ 2 ^ (l + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
        rw [pow_succ 2 (l + 1), pow_succ 2 (z + 1)]; omega
    · have hB' : A = 2 * B + 1 := by omega
      have hAB : A / 2 = B := by omega
      rcases ih (A / 2) hlt with ⟨t, ht⟩ | ⟨l, z, y, hz, hy, he⟩
      · left
        refine ⟨t + 1, ?_⟩
        have h1 : 1 ≤ 2 ^ t := Nat.one_le_two_pow
        rw [pow_succ]; omega
      · right
        refine ⟨l + 1, z + 1, 2 * y + 1, by omega, by rw [pow_succ]; omega, ?_⟩
        have h1 : 2 ^ (z + 1) ≤ 2 ^ (l + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
        rw [pow_succ 2 (l + 1), pow_succ 2 (z + 1)]; omega

/-- L08. Leading-bit normal form of `n = 2^L + A`. -/
theorem L08_log (L A : ℕ) (hA : A < 2 ^ L) : Nat.log 2 (2 ^ L + A) = L := by
  rw [Nat.log_eq_iff (Or.inr ⟨by norm_num, by positivity⟩)]
  constructor
  · omega
  · rw [pow_succ]; omega

theorem L08_b1 (L A : ℕ) (hA : A < 2 ^ L) :
    b1 (2 ^ L + A) = if A = 0 then 0 else Nat.log 2 A + 1 := by
  unfold b1
  rw [L08_log L A hA, Nat.add_sub_cancel_left]
  by_cases h : A = 0
  · rw [if_pos h, if_neg (by omega)]
  · rw [if_neg h, if_pos ⟨by positivity, by omega⟩]

/-- L09. `b2` on all-ones numbers. -/
theorem L09_b2_ones (t : ℕ) : b2 (2 ^ t - 1) = 2 ^ t - 1 := by
  rcases t with _ | t
  · simp [b2]
  · have h1 : 1 ≤ 2 ^ t := Nat.one_le_two_pow
    have hlog : Nat.log 2 (2 ^ (t + 1) - 1) = t := by
      rw [Nat.log_eq_iff (Or.inr ⟨by norm_num, by rw [pow_succ]; omega⟩)]
      constructor <;> rw [pow_succ] <;> omega
    unfold b2
    rw [if_pos (by rw [pow_succ]; omega), hlog]
    have hx : 3 * 2 ^ t - (2 ^ (t + 1) - 1) - 1 = 2 ^ t + 0 := by rw [pow_succ]; omega
    rw [hx, L08_b1 t 0 (by positivity)]
    simp

/-- L10. `b2` and `log` on generic numbers. -/
theorem L10_generic (l z y : ℕ) (hz : z < l) (hy : y < 2 ^ z) :
    Nat.log 2 (2 ^ (l + 1) - 2 ^ (z + 1) + y) = l ∧
      b2 (2 ^ (l + 1) - 2 ^ (z + 1) + y) = 2 ^ (l + 1) - 2 ^ (z + 1) + y + 2 ^ z := by
  have hzl : 2 ^ (z + 1) ≤ 2 ^ l := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hl2 : 2 ^ (l + 1) = 2 * 2 ^ l := by ring
  have hz2 : 2 ^ (z + 1) = 2 * 2 ^ z := by ring
  have hlog : Nat.log 2 (2 ^ (l + 1) - 2 ^ (z + 1) + y) = l := by
    rw [Nat.log_eq_iff (Or.inr ⟨by norm_num, by omega⟩)]
    constructor <;> omega
  refine ⟨hlog, ?_⟩
  unfold b2
  rw [if_pos (by omega), hlog]
  have hx : 3 * 2 ^ l - (2 ^ (l + 1) - 2 ^ (z + 1) + y) - 1 = 2 ^ l + (2 ^ (z + 1) - 1 - y) := by
    omega
  have hD : 2 ^ (z + 1) - 1 - y < 2 ^ l := by omega
  rw [hx, L08_b1 l _ hD, if_neg (show ¬ (2 ^ (z + 1) - 1 - y = 0) by omega)]
  have hlogD : Nat.log 2 (2 ^ (z + 1) - 1 - y) = z := by
    rw [Nat.log_eq_iff (Or.inr ⟨by norm_num, by omega⟩)]
    constructor <;> omega
  rw [hlogD, if_pos (show 0 < z + 1 by omega), Nat.add_sub_cancel]

/-- L18c. In the generic case, `wt (A + 2^z) = wt A + 1`. -/
theorem L18c_wt (l z y : ℕ) (hz : z < l) (hy : y < 2 ^ z) :
    wt (2 ^ (l + 1) - 2 ^ (z + 1) + y + 2 ^ z) = wt (2 ^ (l + 1) - 2 ^ (z + 1) + y) + 1 := by
  obtain ⟨d, rfl⟩ : ∃ d, l = z + d + 1 := ⟨l - z - 1, by omega⟩
  have hD : 1 ≤ 2 ^ (d + 1) := Nat.one_le_two_pow
  have hD2 : 1 ≤ 2 ^ (d + 2) := Nat.one_le_two_pow
  have e1 : 2 ^ (z + d + 1 + 1) - 2 ^ (z + 1) + y = 2 ^ (z + 1) * (2 ^ (d + 1) - 1) + y := by
    have : 2 ^ (z + d + 1 + 1) = 2 ^ (z + 1) * 2 ^ (d + 1) := by ring
    rw [this, Nat.mul_sub, mul_one]
  have e2 : 2 ^ (z + d + 1 + 1) - 2 ^ (z + 1) + y + 2 ^ z = 2 ^ z * (2 ^ (d + 2) - 1) + y := by
    have h3 : 2 ^ (z + d + 1 + 1) = 2 ^ z * 2 ^ (d + 2) := by ring
    have h4 : 2 ^ (z + 1) = 2 * 2 ^ z := by ring
    have h5 : 2 ^ z ≤ 2 ^ z * 2 ^ (d + 2) := Nat.le_mul_of_pos_right _ (by positivity)
    have h6 : 2 * 2 ^ z ≤ 2 ^ z * 2 ^ (d + 2) := by
      rw [show 2 ^ (d + 2) = 4 * 2 ^ d by ring]; nlinarith [Nat.one_le_two_pow (n := d)]
    rw [h3, h4, Nat.mul_sub, mul_one]; omega
  have hy1 : y < 2 ^ (z + 1) := lt_of_lt_of_le hy (Nat.pow_le_pow_right (by norm_num) (by omega))
  rw [e2, e1, L06_wt_concat _ _ _ hy1, L06_wt_concat _ _ _ hy, L06_wt_ones, L06_wt_ones]
  omega


/-! ## Step 2: vanishing -/

/-- L11. `P(n,k) = 0` for `k ≥ wt n + 3`. -/
theorem L11_P_vanish (n k : ℕ) (hk : wt n + 3 ≤ k) : P n k = 0 := by
  induction n using Nat.strong_induction_on generalizing k with
  | _ n ih =>
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have : wt 0 = 0 := by simp [wt]
    rw [L04_P_zero, if_neg (by omega)]
  · obtain ⟨hA1, hA2⟩ := L03_bounds n hn
    rw [L04_P_step n k hn (by omega)]
    set L := Nat.log 2 n with hL
    set A := n - 2 ^ L with hAdef
    have hle : 2 ^ L ≤ n := Nat.pow_log_le_self 2 (by omega)
    have hlt : n < 2 ^ (L + 1) := Nat.lt_pow_succ_log_self (by norm_num) n
    have hnA : n = 2 ^ L + A := by omega
    have hA : A < 2 ^ L := by rw [pow_succ] at hlt; omega
    have hwn : wt n = wt A + 1 := by
      rw [hnA, show 2 ^ L + A = 2 ^ L * 1 + A by ring, L06_wt_concat _ _ _ hA]
      have : wt 1 = 1 := by simp [wt]
      omega
    have hwB : wt (b2 A) ≤ wt A + 1 := by
      rcases L07_dichotomy A with ⟨t, ht⟩ | ⟨l, z, y, hz, hy, hAe⟩
      · rw [ht, L09_b2_ones]; omega
      · rw [hAe, (L10_generic l z y hz hy).2, L18c_wt l z y hz hy]
    rw [ih A hA1 (k - 1) (by omega), ih (b2 A) hA2 k (by omega)]
    ring

/-! ## Step 3: row polynomial recursion -/

/-- L12r. `Q` as a sum over `range (wt n + 2)`. -/
theorem L12r (n : ℕ) (x : ℤ) :
    Q n x = ∑ e ∈ Finset.range (wt n + 2), x ^ e * (P n (wt n + 2 - e) : ℤ) := by
  unfold Q T
  have hs : Finset.Icc 1 (wt n + 2) = (Finset.range (wt n + 2)).map (addLeftEmbedding 1) := by
    ext i; simp only [Finset.mem_Icc, Finset.mem_map, Finset.mem_range, addLeftEmbedding_apply]
    constructor
    · intro h; exact ⟨i - 1, by omega, by omega⟩
    · rintro ⟨e, he, rfl⟩; omega
  rw [hs, Finset.sum_map]
  apply Finset.sum_congr rfl
  intro e he
  simp only [addLeftEmbedding_apply]
  rw [show 1 + e - 1 = e by omega, show wt n + 3 - (1 + e) = wt n + 2 - e by omega]

/-- L12. `Q_0 = 1 + x`. -/
theorem L12_Q_zero (x : ℤ) : Q 0 x = 1 + x := by
  rw [L12r]
  have : wt 0 = 0 := by simp [wt]
  rw [this]
  simp [Finset.sum_range_succ, L04_P_zero]

/-- L12s. For `n > 0`, peel off the top term and unfold `P`. -/
theorem L12s (n : ℕ) (hn : 0 < n) (x : ℤ) :
    Q n x = ((wt (n - 2 ^ Nat.log 2 n) + 2) * (Nat.log 2 n - b1 n + 1) : ℕ) *
        ∑ e ∈ Finset.range (wt n + 1), x ^ e * (P (n - 2 ^ Nat.log 2 n) (wt n + 1 - e) : ℤ) +
      ∑ e ∈ Finset.range (wt n + 1), x ^ e * (P (b2 (n - 2 ^ Nat.log 2 n)) (wt n + 2 - e) : ℤ) +
      x ^ (wt n + 1) := by
  rw [L12r, Finset.sum_range_succ, show wt n + 2 - (wt n + 1) = 1 by omega, L04_P_one n hn,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  push_cast
  rw [mul_one]
  congr 1
  apply Finset.sum_congr rfl
  intro e he
  rw [Finset.mem_range] at he
  rw [L04_P_step n _ hn (by omega), show wt n + 2 - e - 1 = wt n + 1 - e by omega]
  push_cast
  ring

/-- L13. Generic case: `Q_n = c Q_A + Q_{b2 A}` with `c = (wt A + 2)(L - l)`. -/
theorem L13_Q_generic (L l z y : ℕ) (hz : z < l) (hy : y < 2 ^ z)
    (hA : 2 ^ (l + 1) - 2 ^ (z + 1) + y < 2 ^ L) (x : ℤ) :
    Q (2 ^ L + (2 ^ (l + 1) - 2 ^ (z + 1) + y)) x =
      ((wt (2 ^ (l + 1) - 2 ^ (z + 1) + y) + 2) * (L - l) : ℕ) *
          Q (2 ^ (l + 1) - 2 ^ (z + 1) + y) x +
        Q (2 ^ (l + 1) - 2 ^ (z + 1) + y + 2 ^ z) x := by
  set A := 2 ^ (l + 1) - 2 ^ (z + 1) + y with hAdef
  obtain ⟨hlogA, hb2A⟩ := L10_generic l z y hz hy
  have hzl : 2 ^ (z + 1) ≤ 2 ^ l := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hAl : 2 ^ l ≤ A := by
    rw [hAdef]; have : 2 ^ (l + 1) = 2 * 2 ^ l := by ring
    omega
  have hlL : l < L := by
    by_contra hc
    have : 2 ^ L ≤ 2 ^ l := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have hn : 0 < 2 ^ L + A := by positivity
  have hlog : Nat.log 2 (2 ^ L + A) = L := L08_log L A hA
  have hsub : 2 ^ L + A - 2 ^ Nat.log 2 (2 ^ L + A) = A := by rw [hlog]; omega
  have hb1 : b1 (2 ^ L + A) = l + 1 := by
    rw [L08_b1 L A hA, if_neg (by omega), hlogA]
  have hwn : wt (2 ^ L + A) = wt A + 1 := by
    rw [show 2 ^ L + A = 2 ^ L * 1 + A by ring, L06_wt_concat _ _ _ hA]
    have : wt 1 = 1 := by simp [wt]
    omega
  have hwB : wt (A + 2 ^ z) = wt A + 1 := L18c_wt l z y hz hy
  have hBpos : 0 < A + 2 ^ z := by positivity
  have hQA : ∑ e ∈ Finset.range (wt A + 1 + 1), x ^ e * (P A (wt A + 1 + 1 - e) : ℤ) = Q A x := by
    rw [L12r A]
  have hQB : Q (A + 2 ^ z) x = ∑ e ∈ Finset.range (wt A + 1 + 1),
      x ^ e * (P (A + 2 ^ z) (wt A + 1 + 2 - e) : ℤ) + x ^ (wt A + 1 + 1) := by
    rw [L12r, hwB, Finset.sum_range_succ, show wt A + 1 + 2 - (wt A + 1 + 1) = 1 by omega,
      L04_P_one _ hBpos]
    push_cast; ring
  rw [L12s _ hn, hsub, hb1, hlog, hb2A, hwn, hQA, hQB, show L - (l + 1) + 1 = L - l by omega]
  rw [← hAdef, add_assoc]

/-- L14. All-ones case: `Q_n = (c + x) Q_A` with `c = (t+2)(L-t+1)`. -/
theorem L14_Q_ones (L t : ℕ) (ht : t ≤ L) (x : ℤ) :
    Q (2 ^ L + (2 ^ t - 1)) x = (((t + 2) * (L - t + 1) : ℕ) + x) * Q (2 ^ t - 1) x := by
  set A := 2 ^ t - 1 with hAdef
  have h1 : 1 ≤ 2 ^ t := Nat.one_le_two_pow
  have hA : A < 2 ^ L := by
    have : 2 ^ t ≤ 2 ^ L := Nat.pow_le_pow_right (by norm_num) ht
    omega
  have hn : 0 < 2 ^ L + A := by positivity
  have hlog : Nat.log 2 (2 ^ L + A) = L := L08_log L A hA
  have hsub : 2 ^ L + A - 2 ^ Nat.log 2 (2 ^ L + A) = A := by rw [hlog]; omega
  have hwA : wt A = t := L06_wt_ones t
  have hb1 : b1 (2 ^ L + A) = t := by
    rw [L08_b1 L A hA]
    rcases Nat.eq_zero_or_pos t with rfl | htp
    · simp [hAdef]
    · have h2 : 2 ^ 1 ≤ 2 ^ t := Nat.pow_le_pow_right (by norm_num) htp
      rw [if_neg (show ¬ A = 0 by omega)]
      have hlogA : Nat.log 2 A = t - 1 := by
        rw [Nat.log_eq_iff (Or.inr ⟨by norm_num, by omega⟩)]
        have : 2 ^ t = 2 * 2 ^ (t - 1) := by rw [← pow_succ']; congr 1; omega
        constructor
        · omega
        · rw [show t - 1 + 1 = t by omega]; omega
      omega
  have hwn : wt (2 ^ L + A) = t + 1 := by
    rw [show 2 ^ L + A = 2 ^ L * 1 + A by ring, L06_wt_concat _ _ _ hA, hwA]
    have : wt 1 = 1 := by simp [wt]
    omega
  have hPA1 : P A 1 = 1 := by
    rcases Nat.eq_zero_or_pos A with h0 | hpos
    · rw [h0, L04_P_zero]; norm_num
    · exact L04_P_one A hpos
  have hvan : P A (t + 3) = 0 := L11_P_vanish A (t + 3) (by omega)
  have hb2 : b2 A = A := L09_b2_ones t
  have hQA : ∑ e ∈ Finset.range (t + 1 + 1), x ^ e * (P A (t + 1 + 1 - e) : ℤ) = Q A x := by
    rw [L12r A, hwA]
  have hQA' : Q A x = ∑ e ∈ Finset.range (t + 1), x ^ e * (P A (t + 2 - e) : ℤ) + x ^ (t + 1) := by
    rw [L12r A, hwA, Finset.sum_range_succ, show t + 2 - (t + 1) = 1 by omega, hPA1]
    push_cast; ring
  have hS2 : ∑ e ∈ Finset.range (t + 1 + 1), x ^ e * (P A (t + 1 + 2 - e) : ℤ) =
      x * ∑ e ∈ Finset.range (t + 1), x ^ e * (P A (t + 2 - e) : ℤ) := by
    rw [Finset.sum_range_succ', show t + 1 + 2 - 0 = t + 3 by omega, hvan, Finset.mul_sum]
    push_cast
    rw [mul_zero, add_zero]
    apply Finset.sum_congr rfl
    intro e _
    ring
  rw [L12s _ hn, hsub, hb1, hlog, hb2, hwn, hQA, hS2]
  rw [hQA', hwA]
  push_cast
  ring

/-! ## Step 4: facts about A347205 -/

/-- L15v. `v(2^m · odd) = m`. -/
theorem L15v (m o : ℕ) (ho : o % 2 = 1) : padicValNat 2 (2 ^ m * o) = m := by
  rw [padicValNat.mul (by positivity) (by omega), padicValNat.prime_pow,
    padicValNat.eq_zero_of_not_dvd (by omega), add_zero]

/-- L15. `a(2^m (2^t - 1)) = C(t+m, t)`. -/
theorem L15_a_binom (m t : ℕ) : a (2 ^ m * (2 ^ t - 1)) = (t + m).choose t := by
  induction m generalizing t with
  | zero =>
    simp only [pow_zero, one_mul, add_zero, Nat.choose_self]
    induction t with
    | zero => simpa using L05_a_zero
    | succ t ih =>
      have : 2 ^ (t + 1) - 1 = 2 * (2 ^ t - 1) + 1 := by
        rw [pow_succ]; have := Nat.one_le_two_pow (n := t); omega
      rw [this, L05_a_odd, ih]
  | succ m ihm =>
    induction t with
    | zero => simp [L05_a_zero]
    | succ t iht =>
      have h1 : 1 ≤ 2 ^ t := Nat.one_le_two_pow
      have hodd : (2 ^ (t + 1) - 1) % 2 = 1 := by
        rw [pow_succ]; omega
      have hpos : 0 < 2 ^ m * (2 ^ (t + 1) - 1) := by
        apply Nat.mul_pos (by positivity); rw [pow_succ]; omega
      have e1 : 2 ^ (m + 1) * (2 ^ (t + 1) - 1) = 2 * (2 ^ m * (2 ^ (t + 1) - 1)) := by ring
      have e2 : 2 ^ m * (2 ^ (t + 1) - 1) - 2 ^ m = 2 ^ (m + 1) * (2 ^ t - 1) := by
        rw [pow_succ 2 t, pow_succ 2 m, Nat.mul_sub, Nat.mul_sub, mul_one, mul_one]
        rw [show 2 ^ m * (2 ^ t * 2) = 2 ^ m * 2 * 2 ^ t by ring]
        have : 2 ^ m * 2 ≤ 2 ^ m * 2 * 2 ^ t := Nat.le_mul_of_pos_right _ (by positivity)
        omega
      rw [e1, L05_a_even _ hpos, L15v m _ hodd, e2, ihm (t + 1), iht]
      rw [show t + 1 + (m + 1) = (t + m + 1) + 1 by ring, Nat.choose_succ_succ',
        show t + 1 + m = t + m + 1 by ring, show t + (m + 1) = t + m + 1 by ring]
      ring

/-- L16v. For `0 < y < 2^s`, the 2-adic valuation and the lowest-bit removal only see `y`. -/
theorem L16v (s M y : ℕ) (hy0 : 0 < y) (hy : y < 2 ^ s) :
    padicValNat 2 (2 ^ s * M + y) = padicValNat 2 y ∧
      2 ^ s * M + y - 2 ^ padicValNat 2 y = 2 ^ s * M + (y - 2 ^ padicValNat 2 y) := by
  obtain ⟨v, o, ho, rfl⟩ := Nat.exists_eq_two_pow_mul_odd (show y ≠ 0 by omega)
  have ho2 : o % 2 = 1 := Nat.odd_iff.mp ho
  have hvy : padicValNat 2 (2 ^ v * o) = v := L15v v o ho2
  have hvs : v < s := by
    have h1 : 2 ^ v ≤ 2 ^ v * o := Nat.le_mul_of_pos_right _ (by omega)
    exact (Nat.pow_lt_pow_iff_right (by norm_num)).mp (lt_of_le_of_lt h1 hy)
  rw [hvy]
  constructor
  · obtain ⟨r, rfl⟩ : ∃ r, s = v + r + 1 := ⟨s - v - 1, by omega⟩
    have : 2 ^ (v + r + 1) * M + 2 ^ v * o = 2 ^ v * (2 ^ (r + 1) * M + o) := by ring
    have hodd : (2 ^ (r + 1) * M + o) % 2 = 1 := by
      rw [show 2 ^ (r + 1) * M + o = o + 2 * (2 ^ r * M) by ring, Nat.add_mul_mod_self_left]
      exact ho2
    rw [this, L15v v _ hodd]
  · have : 2 ^ v ≤ 2 ^ v * o := Nat.le_mul_of_pos_right _ (by omega)
    omega

/-- L16. Lemma B. -/
theorem L16_lemmaB (j z y : ℕ) (hy : y < 2 ^ z) :
    a (2 ^ (z + 1) * (2 ^ (j + 1) - 1) + y) =
      a (2 ^ (z + 1) * (2 ^ j - 1) + y) + a (2 ^ z * (2 ^ (j + 1) - 1) + y) := by
  induction z generalizing y with
  | zero =>
    obtain rfl : y = 0 := by simpa using hy
    simp only [add_zero, pow_zero, one_mul]
    rw [show 2 ^ (0 + 1) = 2 ^ 1 by rfl, L15_a_binom, L15_a_binom,
      show 2 ^ (j + 1) - 1 = 2 ^ 0 * (2 ^ (j + 1) - 1) by ring, L15_a_binom]
    rw [Nat.choose_succ_self_right, Nat.choose_succ_self_right, Nat.choose_self]
  | succ z ih =>
    rcases Nat.even_or_odd y with ⟨y', hy'⟩ | ⟨y', hy'⟩
    · rcases Nat.eq_zero_or_pos y' with rfl | hy0
      · -- y = 0
        obtain rfl : y = 0 := by omega
        simp only [add_zero]
        rw [L15_a_binom, L15_a_binom, L15_a_binom]
        rw [show j + 1 + (z + 1 + 1) = (j + z + 2) + 1 by ring, Nat.choose_succ_succ',
          show j + (z + 1 + 1) = j + z + 2 by ring, show j + 1 + (z + 1) = j + z + 2 by ring]
      · -- y = 2 y', y' > 0
        have hyz : y' < 2 ^ z := by rw [pow_succ] at hy; omega
        subst hy'
        have split : ∀ s X : ℕ, y' < 2 ^ s →
            a (2 ^ (s + 1) * X + (y' + y')) =
              a (2 ^ s * X + y') + a (2 ^ s * X + (y' - 2 ^ padicValNat 2 y')) := by
          intro s X hs
          obtain ⟨hv, hsub⟩ := L16v s X y' hy0 hs
          have e : 2 ^ (s + 1) * X + (y' + y') = 2 * (2 ^ s * X + y') := by ring
          rw [e, L05_a_even _ (by omega), hv, hsub]
        have hyz1 : y' < 2 ^ (z + 1) :=
          lt_of_lt_of_le hyz (Nat.pow_le_pow_right (by norm_num) (by omega))
        have hy'' : y' - 2 ^ padicValNat 2 y' < 2 ^ z :=
          lt_of_le_of_lt (Nat.sub_le _ _) hyz
        rw [split (z + 1) _ hyz1, split (z + 1) _ hyz1, split z _ hyz, ih y' hyz, ih _ hy'']
        ring
    · -- y = 2 y' + 1
      have hyz : y' < 2 ^ z := by rw [pow_succ] at hy; omega
      subst hy'
      have odd_strip : ∀ s X : ℕ, a (2 ^ (s + 1) * X + (2 * y' + 1)) = a (2 ^ s * X + y') := by
        intro s X
        rw [show 2 ^ (s + 1) * X + (2 * y' + 1) = 2 * (2 ^ s * X + y') + 1 by ring, L05_a_odd]
      rw [odd_strip, odd_strip, odd_strip, ih y' hyz]

/-- L17. Lemma A. -/
theorem L17_lemmaA (ℓ g x : ℕ) (hx : x < 2 ^ ℓ) :
    a (2 ^ (ℓ + g) + x) = a (2 ^ ℓ + x) + g * a x := by
  induction g with
  | zero => simp
  | succ g ih =>
    have hxg : x < 2 ^ (ℓ + g) := lt_of_lt_of_le hx (Nat.pow_le_pow_right (by norm_num) (by omega))
    have hB := L16_lemmaB 0 (ℓ + g) x hxg
    simp only [zero_add, pow_one, pow_zero, Nat.sub_self, mul_zero, mul_one,
      show (2 : ℕ) - 1 = 1 by norm_num] at hB
    rw [show ℓ + (g + 1) = ℓ + g + 1 by ring, hB, ih]
    ring

/-- L18a. The A347205 identity behind the generic case. -/
theorem L18a_generic (L l z y m : ℕ) (hz : z < l) (hy : y < 2 ^ z) (hlL : l < L) :
    a (2 ^ m * (2 * (2 ^ L + (2 ^ (l + 1) - 2 ^ (z + 1) + y)) + 1)) =
      (L - l) * a (2 ^ m * (2 * (2 ^ (l + 1) - 2 ^ (z + 1) + y) + 1)) +
        a (2 ^ m * (2 * (2 ^ (l + 1) - 2 ^ (z + 1) + y + 2 ^ z) + 1)) := by
  obtain ⟨d, rfl⟩ : ∃ d, l = z + d + 1 := ⟨l - z - 1, by omega⟩
  obtain ⟨g, rfl⟩ : ∃ g, L = z + d + 1 + g + 1 := ⟨L - (z + d + 1) - 1, by omega⟩
  obtain ⟨e, he⟩ : ∃ e, 2 ^ d = e + 1 := ⟨2 ^ d - 1, by have := Nat.one_le_two_pow (n := d); omega⟩
  have hAeq : 2 ^ (z + d + 1 + 1) - 2 ^ (z + 1) + y = 2 ^ (z + 1) * (2 * e + 1) + y := by
    have h1 : 2 ^ (z + d + 1 + 1) = 2 ^ (z + 1) * (2 * e + 1) + 2 ^ (z + 1) := by
      rw [show z + d + 1 + 1 = (z + 1) + d + 1 by ring, pow_succ, pow_add, he]; ring
    omega
  rw [hAeq, show z + d + 1 + g + 1 - (z + d + 1) = g + 1 by omega]
  have hz2 : 2 ^ (z + 1) = 2 * 2 ^ z := by ring
  -- Lemma A
  have hxlt : 2 ^ m * (2 * (2 ^ (z + 1) * (2 * e + 1) + y) + 1) < 2 ^ (m + (z + d + 1) + 2) := by
    have hb : 2 * (2 ^ (z + 1) * (2 * e + 1) + y) + 1 < 2 ^ (z + d + 1 + 2) := by
      rw [show 2 ^ (z + d + 1 + 2) = 2 ^ z * 2 ^ d * 8 by ring, he, hz2]
      nlinarith
    calc 2 ^ m * (2 * (2 ^ (z + 1) * (2 * e + 1) + y) + 1) < 2 ^ m * 2 ^ (z + d + 1 + 2) :=
          Nat.mul_lt_mul_of_pos_left hb (by positivity)
      _ = 2 ^ (m + (z + d + 1) + 2) := by ring
  have hA' := L17_lemmaA (m + (z + d + 1) + 2) g _ hxlt
  -- Lemma B
  have hY : 2 ^ m * (2 * y + 1) < 2 ^ (m + z + 1) := by
    calc 2 ^ m * (2 * y + 1) < 2 ^ m * 2 ^ (z + 1) :=
          Nat.mul_lt_mul_of_pos_left (by rw [hz2]; omega) (by positivity)
      _ = 2 ^ (m + z + 1) := by ring
  have hB := L16_lemmaB (d + 1) (m + z + 1) (2 ^ m * (2 * y + 1)) hY
  have p1 : 2 ^ (d + 1) - 1 = 2 * e + 1 := by rw [pow_succ]; omega
  have p2 : 2 ^ (d + 1 + 1) - 1 = 4 * e + 3 := by rw [pow_succ, pow_succ]; omega
  rw [p1, p2] at hB
  have eN : 2 ^ m * (2 * (2 ^ (z + d + 1 + g + 1) + (2 ^ (z + 1) * (2 * e + 1) + y)) + 1) =
      2 ^ (m + (z + d + 1) + 2 + g) + 2 ^ m * (2 * (2 ^ (z + 1) * (2 * e + 1) + y) + 1) := by ring
  have eL : 2 ^ (m + (z + d + 1) + 2) + 2 ^ m * (2 * (2 ^ (z + 1) * (2 * e + 1) + y) + 1) =
      2 ^ (m + z + 1 + 1) * (4 * e + 3) + 2 ^ m * (2 * y + 1) := by
    rw [show 2 ^ (m + (z + d + 1) + 2) = 2 ^ (m + z + 3) * 2 ^ d by ring, he]; ring
  have eB1 : 2 ^ (m + z + 1 + 1) * (2 * e + 1) + 2 ^ m * (2 * y + 1) =
      2 ^ m * (2 * (2 ^ (z + 1) * (2 * e + 1) + y) + 1) := by ring
  have eB2 : 2 ^ (m + z + 1) * (4 * e + 3) + 2 ^ m * (2 * y + 1) =
      2 ^ m * (2 * (2 ^ (z + 1) * (2 * e + 1) + y + 2 ^ z) + 1) := by ring
  rw [eN, hA', eL, hB, eB1, eB2]
  ring

/-- L18b. The A347205 identity behind the all-ones case. -/
theorem L18b_ones (L t m : ℕ) (ht : t ≤ L) :
    a (2 ^ m * (2 * (2 ^ L + (2 ^ t - 1)) + 1)) =
      (t + 2 + m).choose (t + 2) + (L - t) * (t + 1 + m).choose (t + 1) := by
  have h1 : 1 ≤ 2 ^ t := Nat.one_le_two_pow
  have hx : 2 ^ m * (2 ^ (t + 1) - 1) < 2 ^ (m + t + 1) := by
    have h2 : 1 ≤ 2 ^ (t + 1) := Nat.one_le_two_pow
    calc 2 ^ m * (2 ^ (t + 1) - 1) < 2 ^ m * 2 ^ (t + 1) :=
          Nat.mul_lt_mul_of_pos_left (by omega) (by positivity)
      _ = 2 ^ (m + t + 1) := by ring
  have hA := L17_lemmaA (m + t + 1) (L - t) (2 ^ m * (2 ^ (t + 1) - 1)) hx
  have e1 : 2 ^ m * (2 * (2 ^ L + (2 ^ t - 1)) + 1) =
      2 ^ (m + t + 1 + (L - t)) + 2 ^ m * (2 ^ (t + 1) - 1) := by
    rw [show m + t + 1 + (L - t) = m + L + 1 by omega]
    have : 2 * (2 ^ L + (2 ^ t - 1)) + 1 = 2 ^ (L + 1) + (2 ^ (t + 1) - 1) := by
      rw [pow_succ, pow_succ]; omega
    rw [this, mul_add]; ring_nf
  have e2 : 2 ^ (m + t + 1) + 2 ^ m * (2 ^ (t + 1) - 1) = 2 ^ m * (2 ^ (t + 2) - 1) := by
    have h3 : 1 ≤ 2 ^ (t + 1) := Nat.one_le_two_pow
    have : 2 ^ (t + 2) - 1 = 2 ^ (t + 1) + (2 ^ (t + 1) - 1) := by rw [pow_succ 2 (t + 1)]; omega
    rw [this, mul_add]; ring_nf
  rw [e1, hA, e2, L15_a_binom, L15_a_binom]

/-! ## Step 5: conjecture 4, generalized -/

/-- L18. The master identity `Q_n(m) = (wt n + 1)! a(2^m (2n+1))`. -/
theorem L18_master (n m : ℕ) :
    Q n (m : ℤ) = ((wt n + 1).factorial * a (2 ^ m * (2 * n + 1)) : ℕ) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [L12_Q_zero]
    have h := L15_a_binom m 1
    have hw0 : wt 0 = 0 := by simp [wt]
    simp only [pow_one, show (2 : ℕ) - 1 = 1 by norm_num, mul_one] at h
    rw [hw0, show 2 * 0 + 1 = 1 by norm_num, mul_one, h, Nat.choose_one_right]
    push_cast; ring
  · set L := Nat.log 2 n with hL
    set A := n - 2 ^ L with hAdef
    have hle : 2 ^ L ≤ n := Nat.pow_log_le_self 2 (by omega)
    have hlt : n < 2 ^ (L + 1) := Nat.lt_pow_succ_log_self (by norm_num) n
    have hnA : n = 2 ^ L + A := by omega
    have hA : A < 2 ^ L := by rw [pow_succ] at hlt; omega
    have hwn : wt n = wt A + 1 := by
      rw [hnA, show 2 ^ L + A = 2 ^ L * 1 + A by ring, L06_wt_concat _ _ _ hA]
      have : wt 1 = 1 := by simp [wt]
      omega
    rcases L07_dichotomy A with ⟨t, ht⟩ | ⟨l, z, y, hz, hy, hAe⟩
    · -- all-ones case
      have htL : t ≤ L := by
        by_contra hc
        have : 2 ^ L ≤ 2 ^ t - 1 := by
          have := Nat.pow_le_pow_right (show 0 < 2 by norm_num) (show L + 1 ≤ t by omega)
          rw [pow_succ] at this; omega
        omega
      have ihA := ih A (by omega)
      have hwA : wt A = t := by rw [ht, L06_wt_ones]
      have h2A : 2 * A + 1 = 2 ^ (t + 1) - 1 := by
        rw [ht, pow_succ]; have := Nat.one_le_two_pow (n := t); omega
      rw [h2A, L15_a_binom, hwA] at ihA
      rw [hnA, ht, L14_Q_ones L t htL, ← ht, ihA, ← hnA, hwn, hwA, hnA, ht, L18b_ones L t m htL]
      have key := Nat.add_one_mul_choose_eq (t + 1 + m) (t + 1)
      rw [show t + 1 + m + 1 = t + 2 + m by omega,
        show t + 1 + 1 = t + 2 by omega] at key
      rw [show t + 1 + 1 = t + 2 by omega, Nat.factorial_succ (t + 1)]
      have hcast : ((L - t : ℕ) : ℤ) = (L : ℤ) - t := by push_cast [Nat.cast_sub htL]; ring
      have keyz : ((t + 2 + m : ℕ) : ℤ) * ((t + 1 + m).choose (t + 1) : ℕ) =
          ((t + 2 + m).choose (t + 2) : ℕ) * ((t + 2 : ℕ) : ℤ) := by exact_mod_cast key
      push_cast at keyz ⊢
      rw [hcast]
      linear_combination ((t + 1).factorial : ℤ) * keyz
    · -- generic case
      have hl : 2 ^ l ≤ A := by
        rw [hAe]
        have h1 : 2 ^ (z + 1) ≤ 2 ^ l := Nat.pow_le_pow_right (by norm_num) (by omega)
        have h2 : 2 ^ (l + 1) = 2 * 2 ^ l := by ring
        omega
      have hlL : l < L := by
        by_contra hc
        have : 2 ^ L ≤ 2 ^ l := Nat.pow_le_pow_right (by norm_num) (by omega)
        omega
      have hB : A + 2 ^ z < 2 ^ (l + 1) := by
        rw [hAe]
        have h1 : 2 ^ (z + 1) ≤ 2 ^ (l + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
        have h2 : 2 ^ (z + 1) = 2 * 2 ^ z := by ring
        omega
      have hlL' : 2 ^ (l + 1) ≤ 2 ^ L := Nat.pow_le_pow_right (by norm_num) (by omega)
      have ihA := ih A (by omega)
      have ihB := ih (A + 2 ^ z) (by omega)
      have hwB : wt (A + 2 ^ z) = wt A + 1 := by rw [hAe]; exact L18c_wt l z y hz hy
      rw [hnA, hAe, L13_Q_generic L l z y hz hy (hAe ▸ hA), ← hAe, ihA, ihB, hwB, ← hnA, hwn,
        hnA, hAe, L18a_generic L l z y m hz hy hlL, ← hAe]
      rw [show wt A + 1 + 1 = wt A + 2 by omega, Nat.factorial_succ (wt A + 1)]
      push_cast
      ring

/-! ## Step 6: conjectures 1, 2, 4 -/

/-- L19. `Q_n(0) = T(n,1)`. -/
theorem L19_Q_eval_zero (n : ℕ) : Q n 0 = (T n 1 : ℤ) := by
  unfold Q
  rw [Finset.sum_eq_single 1]
  · simp
  · intro i hi hne
    rw [Finset.mem_Icc] at hi
    rw [zero_pow (by omega), zero_mul]
  · intro h; exact absurd (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩) h

/-- L20. `Q_n(-1) = 0`. -/
theorem L20_Q_neg_one (n : ℕ) : Q n (-1) = 0 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [L12_Q_zero]; norm_num
  · set L := Nat.log 2 n with hL
    set A := n - 2 ^ L with hAdef
    have hle : 2 ^ L ≤ n := Nat.pow_log_le_self 2 (by omega)
    have hlt : n < 2 ^ (L + 1) := Nat.lt_pow_succ_log_self (by norm_num) n
    have hnA : n = 2 ^ L + A := by omega
    have hA : A < 2 ^ L := by rw [pow_succ] at hlt; omega
    rcases L07_dichotomy A with ⟨t, ht⟩ | ⟨l, z, y, hz, hy, hAe⟩
    · have htL : t ≤ L := by
        by_contra hc
        have : 2 ^ L ≤ 2 ^ t - 1 := by
          have := Nat.pow_le_pow_right (show 0 < 2 by norm_num) (show L + 1 ≤ t by omega)
          rw [pow_succ] at this; omega
        omega
      have ihA := ih A (by omega)
      rw [hnA, ht, L14_Q_ones L t htL, ← ht, ihA, mul_zero]
    · have hl : 2 ^ l ≤ A := by
        rw [hAe]
        have h1 : 2 ^ (z + 1) ≤ 2 ^ l := Nat.pow_le_pow_right (by norm_num) (by omega)
        have h2 : 2 ^ (l + 1) = 2 * 2 ^ l := by ring
        omega
      have hlL : l < L := by
        by_contra hc
        have : 2 ^ L ≤ 2 ^ l := Nat.pow_le_pow_right (by norm_num) (by omega)
        omega
      have hB : A + 2 ^ z < 2 ^ (l + 1) := by
        rw [hAe]
        have h1 : 2 ^ (z + 1) ≤ 2 ^ (l + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
        have h2 : 2 ^ (z + 1) = 2 * 2 ^ z := by ring
        omega
      have hlL' : 2 ^ (l + 1) ≤ 2 ^ L := Nat.pow_le_pow_right (by norm_num) (by omega)
      have ihA := ih A (by omega)
      have ihB := ih (A + 2 ^ z) (by omega)
      rw [hnA, hAe, L13_Q_generic L l z y hz hy (hAe ▸ hA), ← hAe, ihA, ihB]
      ring

/-- L21. The alternating sum is `-Q_n(-1)`. -/
theorem L21_alt_sum (n : ℕ) :
    ∑ k ∈ Finset.Icc 1 (wt n + 2), (-1 : ℤ) ^ k * (T n k : ℤ) = -Q n (-1) := by
  unfold Q
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro k hk
  rw [Finset.mem_Icc] at hk
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  rw [show j + 1 - 1 = j by omega, pow_succ]
  ring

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
  have h := L22_conj4 1 k
  simp only [one_pow, one_mul, pow_one] at h
  have hv : padicValNat 2 (2 * k + 1) = 0 := padicValNat.eq_zero_of_not_dvd (by omega)
  have ha : A347205 (2 * (2 * k + 1)) = a k + a (2 * k) := by
    show a (2 * (2 * k + 1)) = a k + a (2 * k)
    rw [L05_a_even _ (by omega), hv, pow_zero, show 2 * k + 1 - 1 = 2 * k by omega, L05_a_odd]
  rw [ha] at h
  exact_mod_cast h

/-- L24. `a(2^j (2k+1)) = Σ_{i ≤ j} a(2^i k)`. -/
theorem L24_a_odd_part (j k : ℕ) :
    a (2 ^ j * (2 * k + 1)) = ∑ i ∈ Finset.range (j + 1), a (2 ^ i * k) := by
  induction j with
  | zero => simp [L05_a_odd]
  | succ j ih =>
    rw [Finset.sum_range_succ, ← ih, pow_succ, mul_comm (2 ^ j) 2, mul_assoc,
      L05_a_even _ (by positivity), L15v j (2 * k + 1) (by omega)]
    congr 2
    have : 2 ^ j * (2 * k + 1) = 2 * (2 ^ j * k) + 2 ^ j := by ring
    rw [this, Nat.add_sub_cancel]
    ring

theorem wt_zero : wt 0 = 0 := by simp [wt]

theorem wt_eq_zero (k : ℕ) (h : wt k = 0) : k = 0 := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    rcases Nat.eq_zero_or_pos k with hk | hk
    · exact hk
    · rw [L06a] at h
      have h2 : k / 2 = 0 := ih (k / 2) (by omega) (by omega)
      omega

theorem wt_le (n k : ℕ) (hk : k < 2 ^ n) : wt k ≤ n := by
  induction n generalizing k with
  | zero => simp at hk; subst hk; simp [wt_zero]
  | succ n ih =>
    rw [L06a]
    have := ih (k / 2) (by rw [pow_succ] at hk; omega)
    omega

theorem sum_range_two_mul (f : ℕ → ℕ) (m : ℕ) :
    ∑ k ∈ Finset.range (2 * m), f k = ∑ k ∈ Finset.range m, (f (2 * k) + f (2 * k + 1)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show 2 * (m + 1) = 2 * m + 1 + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ,
      ih, Finset.sum_range_succ]
    ring

/-- L25. Base values and recursion of `H`. -/
theorem L25_H_zero_weight (n j : ℕ) : H n j 0 = 1 := by
  unfold H
  rw [Finset.sum_filter, Finset.sum_eq_single 0]
  · simp [wt_zero, L05_a_zero]
  · intro k _ hk
    rw [if_neg (fun h => hk (wt_eq_zero k h))]
  · intro h
    exact absurd (Finset.mem_range.2 (by positivity)) h

theorem L25_H_zero_bits (j w : ℕ) : H 0 j (w + 1) = 0 := by
  unfold H
  rw [pow_zero, Finset.sum_filter, Finset.sum_range_one, wt_zero]
  simp

theorem L25_H_step (n j w : ℕ) :
    H (n + 1) j (w + 1) = H n (j + 1) (w + 1) + ∑ i ∈ Finset.range (j + 1), H n i w := by
  simp only [H, Finset.sum_filter]
  rw [pow_succ, mul_comm (2 ^ n) 2, sum_range_two_mul, Finset.sum_add_distrib]
  congr 1
  · apply Finset.sum_congr rfl
    intro k _
    rw [L06_wt_double, show 2 ^ j * (2 * k) = 2 ^ (j + 1) * k by ring]
  · rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro k _
    rw [L06_wt_double_add_one, L24_a_odd_part]
    by_cases hk : wt k = w
    · simp [hk]
    · rw [if_neg (by omega)]
      simp [hk]

theorem hockey (n w j : ℕ) :
    ∑ i ∈ Finset.range (j + 1), ((n + i).choose w : ℤ) =
      ((n + j + 1).choose (w + 1) : ℤ) - (n.choose (w + 1) : ℤ) := by
  induction j with
  | zero =>
    rw [zero_add, Finset.sum_range_one, add_zero, Nat.choose_succ_succ' n w]
    push_cast; ring
  | succ j ih =>
    rw [Finset.sum_range_succ, ih, show n + (j + 1) + 1 = (n + j + 1) + 1 by ring,
      Nat.choose_succ_succ' (n + j + 1) w, show n + (j + 1) = n + j + 1 by ring]
    push_cast; ring

theorem L26' (n : ℕ) : ∀ j w : ℕ, (H n j (w + 1) : ℤ) =
    (n.choose (w + 1) * (n + j).choose (w + 1) : ℕ) - (n.choose (w + 2) * (n + j).choose w : ℕ) := by
  induction n with
  | zero => intro j w; rw [L25_H_zero_bits]; simp
  | succ n ih =>
    intro j w
    rw [L25_H_step]
    push_cast
    rw [ih (j + 1) w, show n + (j + 1) = n + j + 1 by ring, show n + 1 + j = n + j + 1 by ring]
    rcases w with _ | v
    · simp only [L25_H_zero_weight, Finset.sum_const, Finset.card_range]
      rw [Nat.choose_succ_succ' n 1]
      simp only [Nat.choose_one_right, Nat.choose_zero_right]
      push_cast
      ring_nf
      simp only [Nat.choose_one_right]
      push_cast
      ring
    · rw [Finset.sum_congr rfl (fun i _ => ih i v), Finset.sum_sub_distrib]
      push_cast
      rw [← Finset.mul_sum, ← Finset.mul_sum, hockey, hockey, Nat.choose_succ_succ' n (v + 1),
        Nat.choose_succ_succ' n (v + 2)]
      push_cast; ring

/-- L26. Closed form of `H` for `w ≥ 1`. -/
theorem L26_H_closed (n j w : ℕ) (hw : 1 ≤ w) :
    (H n j w : ℤ) = (n.choose w * (n + j).choose w : ℕ) -
      (n.choose (w + 1) * (n + j).choose (w - 1) : ℕ) := by
  obtain ⟨v, rfl⟩ : ∃ v, w = v + 1 := ⟨w - 1, by omega⟩
  rw [L26', Nat.add_sub_cancel]

/-- L27. Identity (d). -/
theorem L27_identity_d (n w : ℕ) :
    (w + 1) * (H n 0 w + H n 1 w) = 2 * (n.choose w * (n + 2).choose w) := by
  rcases w with _ | v
  · simp [L25_H_zero_weight]
  rcases lt_or_ge n (v + 1) with hn | hn
  · have h0 := L26' n 0 v
    have h1 := L26' n 1 v
    rw [Nat.choose_eq_zero_of_lt hn, Nat.choose_eq_zero_of_lt (show n < v + 2 by omega)] at h0 h1
    simp only [zero_mul, Nat.cast_zero, sub_zero] at h0 h1
    have e0 : H n 0 (v + 1) = 0 := by exact_mod_cast h0
    have e1 : H n 1 (v + 1) = 0 := by exact_mod_cast h1
    rw [e0, e1, Nat.choose_eq_zero_of_lt hn]
    simp
  obtain ⟨r, rfl⟩ : ∃ r, n = v + 1 + r := ⟨n - (v + 1), by omega⟩
  have h0 := L26' (v + 1 + r) 0 v
  have h1 := L26' (v + 1 + r) 1 v
  have R1 := Nat.choose_succ_right_eq (v + 1 + r) (v + 1)
  have R2 := Nat.choose_succ_right_eq (v + 1 + r) v
  have R3 := Nat.choose_succ_succ' (v + 1 + r) v
  have R4 := Nat.choose_succ_right_eq (v + 1 + r + 1) v
  have R5 := Nat.choose_succ_succ' (v + 1 + r + 1) v
  rw [show v + 1 + r - (v + 1) = r by omega] at R1
  rw [show v + 1 + r - v = r + 1 by omega] at R2
  rw [show v + 1 + r + 1 - v = r + 2 by omega] at R4
  rw [show v + 1 + r + 0 = v + 1 + r by ring] at h0
  rw [show v + 1 + r + 1 + 1 = v + 1 + r + 2 by ring] at R5
  qify at R1 R2 R3 R4 R5 h0 h1 ⊢
  rw [h0, h1]
  set c : ℚ := ((v + 1 + r).choose (v + 1) : ℚ)
  have hd : ((v + 1 + r).choose v : ℚ) = c * (v + 1) / (r + 1) := by
    rw [eq_div_iff (by positivity)]; linarith
  have he : ((v + 1 + r).choose (v + 2) : ℚ) = c * r / (v + 2) := by
    rw [eq_div_iff (by positivity)]; linarith
  have hf : ((v + 1 + r + 1).choose (v + 1) : ℚ) = c * (v + 1) / (r + 1) + c := by
    rw [R3, hd]
  have hg : ((v + 1 + r + 1).choose v : ℚ) = (c * (v + 1) / (r + 1) + c) * (v + 1) / (r + 2) := by
    rw [eq_div_iff (by positivity), ← hf]; linarith
  rw [R5, hd, he, hf, hg]
  field_simp
  ring

/-- L28. Fibering the sum over `k < 2^n` by binary weight. -/
theorem L28_fiber (n : ℕ) :
    ∑ k ∈ Finset.range (2 ^ n), (wt k + 1).factorial * (a k + a (2 * k)) =
      ∑ w ∈ Finset.range (n + 1), (w + 1).factorial * (H n 0 w + H n 1 w) := by
  rw [← Finset.sum_fiberwise_of_maps_to (g := wt) (t := Finset.range (n + 1))
    (fun k hk => Finset.mem_range.2 (Nat.lt_succ_of_le (wt_le n k (Finset.mem_range.1 hk))))]
  apply Finset.sum_congr rfl
  intro w _
  unfold H
  rw [← Finset.sum_add_distrib, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k hk
  rw [(Finset.mem_filter.1 hk).2]
  simp

/-- L29. The weighted sum equals `2 ρ(n+2, n)`. -/
theorem L29_to_rho (n : ℕ) :
    ∑ w ∈ Finset.range (n + 1), (w + 1).factorial * (H n 0 w + H n 1 w) = 2 * rho (n + 2) n := by
  rw [rho, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro w _
  rw [Nat.factorial_succ, mul_comm (w + 1), mul_assoc, L27_identity_d]
  ring

/-! ## Step 8: the recurrence for `ρ(n+2, n)` (a Zeilberger certificate) -/

/-- Summand of `ρ(n+2, n)` over `ℚ`. -/
def sQ (n w : ℕ) : ℚ := (w.factorial : ℚ) * ((n + 2).choose w : ℚ) * (n.choose w : ℚ)

/-- Certificate polynomial. -/
def qC (n w : ℕ) : ℚ := (w : ℚ) ^ 2 - (2 * n + 5) * w + (n ^ 2 + 4 * n + 2)

/-- Certificate. -/
def Gc (n : ℕ) : ℕ → ℚ
  | 0 => 0
  | E + 1 => sQ (n + 1) E * qC n (E + 1)

theorem dA (m E : ℕ) : ((m + 1).descFactorial (E + 1) : ℚ) = (m + 1) * m.descFactorial E := by
  rw [Nat.succ_descFactorial_succ]; push_cast; ring

theorem dB (m E : ℕ) : (m.descFactorial (E + 1) : ℚ) = ((m : ℚ) - E) * m.descFactorial E := by
  rw [Nat.descFactorial_succ]
  by_cases h : E ≤ m
  · push_cast [Nat.cast_sub h]; ring
  · rw [(Nat.descFactorial_eq_zero_iff_lt).2 (by omega)]; simp

theorem dC (m E : ℕ) :
    (m.descFactorial E : ℚ) = ((m : ℚ) + 1 - E) * (m + 1).descFactorial E / (m + 1) := by
  rw [eq_div_iff (by positivity)]
  have h1 := dA m E
  have h2 := dB (m + 1) E
  push_cast at h2
  linarith

theorem sQ_D (m w : ℕ) :
    sQ m w = ((m + 2).descFactorial w : ℚ) * (m.descFactorial w : ℚ) / (w.factorial : ℚ) := by
  rw [sQ, Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_factorial_mul_choose]
  push_cast
  field_simp

theorem term_cert (n w : ℕ) :
    sQ (n + 2) w - (2 * n + 6) * sQ (n + 1) w + (n + 1) * (n + 3) * sQ n w =
      Gc n (w + 1) - Gc n w := by
  rcases w with _ | E
  · simp [sQ, Gc, qC]; ring
  simp only [Gc, sQ_D]
  rw [show n + 2 + 2 = n + 3 + 1 by ring, dA (n + 3) E, show n + 1 + 2 = n + 2 + 1 by ring,
    dA (n + 2) E, show n + 2 = n + 1 + 1 by ring, dA (n + 1) E, dA n E, dB n E,
    Nat.factorial_succ]
  rw [dC n E, dC (n + 1) E, dC (n + 1 + 1) E]
  simp only [qC]
  push_cast
  have e3 : (n : ℚ) + 1 + 1 + 1 ≠ 0 := by positivity
  have e2 : (n : ℚ) + 1 + 1 ≠ 0 := by positivity
  have e1 : (n : ℚ) + 1 ≠ 0 := by positivity
  have ef : ((E.factorial : ℕ) : ℚ) ≠ 0 := by positivity
  rw [show n + 3 = n + 1 + 1 + 1 by ring]
  field_simp
  ring

theorem rhoQ (n M : ℕ) (hM : n + 1 ≤ M) :
    (rho (n + 2) n : ℚ) = ∑ w ∈ Finset.range M, sQ n w := by
  rw [rho]
  push_cast
  apply Finset.sum_subset (by intro x; simp only [Finset.mem_range]; omega)
  intro w _ hw
  have h0 : n.choose w = 0 := Nat.choose_eq_zero_of_lt (by simp at hw; omega)
  simp [h0]

theorem rho_rec (n : ℕ) :
    (rho (n + 2 + 2) (n + 2) : ℚ) - (2 * n + 6) * rho (n + 1 + 2) (n + 1) +
      (n + 1) * (n + 3) * rho (n + 2) n = 0 := by
  rw [rhoQ (n + 2) (n + 3) (by omega), rhoQ (n + 1) (n + 3) (by omega), rhoQ n (n + 3) (by omega),
    Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib,
    Finset.sum_congr rfl (fun w _ => term_cert n w), Finset.sum_range_sub, Gc, Gc, sQ,
    Nat.choose_eq_zero_of_lt (show n + 1 < n + 2 by omega)]
  simp

/-- L30. `ρ(n+2, n) = A052852(n+1)`. -/
theorem L30_rho_A052852 (n : ℕ) : (rho (n + 2) n : ℤ) = A052852 (n + 1) := by
  have key : ∀ n : ℕ, (rho (n + 2) n : ℤ) = A052852 (n + 1) ∧
      (rho (n + 1 + 2) (n + 1) : ℤ) = A052852 (n + 1 + 1) := by
    intro n
    induction n with
    | zero =>
      constructor
      · simp [rho, A052852]
      · simp [rho, A052852, Finset.sum_range_succ]
    | succ n ih =>
      refine ⟨ih.2, ?_⟩
      have hA : A052852 (n + 1 + 1 + 1) = (2 * ((n + 1 : ℕ) : ℤ) + 4) * A052852 (n + 1 + 1) -
          (((n + 1 : ℕ) : ℤ) ^ 2 + 2 * ((n + 1 : ℕ) : ℤ)) * A052852 (n + 1) := by
        rw [show n + 1 + 1 + 1 = (n + 1) + 2 by ring, A052852]
      rw [hA, ← ih.1, ← ih.2]
      have hr := rho_rec n
      rw [show n + 2 + 2 = n + 1 + 1 + 2 by ring, show n + 2 = n + 1 + 1 by ring] at hr
      qify
      linarith
  exact (key n).1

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
