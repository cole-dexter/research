import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R3

/-!
# W-weight descendant obstructions and 2-adic cross-coupling reduction for Erdős 1052

Using `ThreeWeight.weight_exists` with indicator tolls `toll_q(p) = [p = q]` for primes `q > 3`,
every admissible exponent pair `(a, e)` satisfies `W_q(2^a + 1) + W_q(3^e + 1) <= 1`.
This forces:
1. Eleven primitive `W_q`-descendant congruence exclusions on `e` not covered by `{502..797}`:
   `e % (2 * d) != d` for `d in {6, 8, 9, 10, 12, 14, 15, 17, 21, 33, 39}`.
   In particular `e % 16 != 8` (eliminating `v_2(e) = 3` completely).
2. Direct cross-coupling obstructions between `a` and `e`:
   - via `W_5`: `e % 4 = 2` forbids `a % 4 = 2`, `a % 18 = 9`, and `a % 22 = 11`;
   - via `W_7`: `e % 6 = 3` or `e % 8 = 4` forbids `a % 12 = 6`, `a % 30 = 15`, and `a % 32 = 16`.
3. A 4-way 2-adic reduction on `e` (`Odd e`, `e % 4 = 2`, `e % 8 = 4`, `16 | e`), each carrying
   all newly proved exclusions and cross-couplings.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R3_H1_R1

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R3

private lemma pow_add_one_dvd_of_mod {b d m : ℕ} (h : m % (2 * d) = d) :
    b ^ d + 1 ∣ b ^ m + 1 := by
  have hm : m = d * (2 * (m / (2 * d)) + 1) := by
    have hdiv := Nat.div_add_mod m (2 * d)
    rw [h] at hdiv
    linarith
  rw [hm, pow_mul]
  simpa only [one_pow] using
    (odd_two_mul_add_one (m / (2 * d))).nat_add_dvd_pow_add_pow (b ^ d) 1

private lemma W_le_of_dvd {W : ℕ → ℕ}
    (hmul : ∀ x y : ℕ, x ≠ 0 → y ≠ 0 → W (x * y) = W x + W y)
    {c m : ℕ} (hdvd : c ∣ m) (hm : m ≠ 0) : W c ≤ W m := by
  obtain ⟨k, rfl⟩ := hdvd
  have hc : c ≠ 0 := left_ne_zero_of_mul hm
  have hk : k ≠ 0 := right_ne_zero_of_mul hm
  rw [hmul c k hc hk]
  exact Nat.le_add_right (W c) (W k)

private lemma W_mul_le_of_dvd {W : ℕ → ℕ}
    (hmul : ∀ x y : ℕ, x ≠ 0 → y ≠ 0 → W (x * y) = W x + W y)
    {c d m : ℕ} (hdvd : c * d ∣ m) (hm : m ≠ 0) : W c + W d ≤ W m := by
  have hle := W_le_of_dvd hmul hdvd hm
  have hcd : c * d ≠ 0 := fun h0 => hm (by obtain ⟨k, rfl⟩ := hdvd; simp [h0])
  rw [hmul c d (left_ne_zero_of_mul hcd) (right_ne_zero_of_mul hcd)] at hle
  exact hle

private lemma W_prime_ge_of_dvd {W toll : ℕ → ℕ}
    (hmul : ∀ x y : ℕ, x ≠ 0 → y ≠ 0 → W (x * y) = W x + W y)
    (hstep : ∀ p : ℕ, p.Prime → 3 < p → W (p + 1) + toll p = W p)
    {p r : ℕ} (hp : p.Prime) (hp3 : 3 < p) (hr : r ∣ p + 1) :
    W r ≤ W p := by
  have h1 : W r ≤ W (p + 1) := W_le_of_dvd hmul hr (Nat.succ_ne_zero p)
  have h2 := hstep p hp hp3
  omega

private lemma W_prime_ge_two_of_sq_dvd {W toll : ℕ → ℕ}
    (hmul : ∀ x y : ℕ, x ≠ 0 → y ≠ 0 → W (x * y) = W x + W y)
    (hstep : ∀ p : ℕ, p.Prime → 3 < p → W (p + 1) + toll p = W p)
    {p r : ℕ} (hp : p.Prime) (hp3 : 3 < p) (hr : r * r ∣ p + 1) :
    W r + W r ≤ W p := by
  have h1 : W r + W r ≤ W (p + 1) := W_mul_le_of_dvd hmul hr (Nat.succ_ne_zero p)
  have h2 := hstep p hp hp3
  omega

private lemma indicator_weight_le_one {a e : ℕ}
    (hP : ∃ P : Finset ℕ, (∀ p ∈ P, p.Prime ∧ 3 < p) ∧
      ∀ W toll : ℕ → ℕ, (∀ x y : ℕ, x ≠ 0 → y ≠ 0 → W (x * y) = W x + W y) →
        (∀ p : ℕ, p.Prime → 3 < p → W (p + 1) + toll p = W p) →
        W (2 ^ a + 1) + W (3 ^ e + 1) = (a + 1) * W 2 + e * W 3 + ∑ p ∈ P, toll p)
    (q : ℕ) (hq : q.Prime) (hq3 : 3 < q) :
    ∃ W : ℕ → ℕ,
      (∀ x y : ℕ, x ≠ 0 → y ≠ 0 → W (x * y) = W x + W y) ∧
      (∀ p : ℕ, p.Prime → 3 < p → W (p + 1) + (if p = q then 1 else 0) = W p) ∧
      1 ≤ W q ∧
      W (2 ^ a + 1) + W (3 ^ e + 1) ≤ 1 := by
  classical
  obtain ⟨P, _, hbal⟩ := hP
  let toll : ℕ → ℕ := fun p => if p = q then 1 else 0
  obtain ⟨W, hw2, hw3, hmul, hstep⟩ := ThreeWeight.weight_exists 0 0 toll
  have hsum : W (2 ^ a + 1) + W (3 ^ e + 1) = ∑ p ∈ P, toll p := by
    have h := hbal W toll hmul hstep
    simpa [hw2, hw3] using h
  have hle : ∑ p ∈ P, toll p ≤ 1 := by
    simp only [toll, Finset.sum_ite_eq']
    split_ifs <;> omega
  have hwq : 1 ≤ W q := by
    have h := hstep q hq hq3
    simp [toll] at h
    omega
  exact ⟨W, hmul, hstep, hwq, by omega⟩

private lemma excl_e_6 {a e : ℕ}
    (hP : ∃ P : Finset ℕ, (∀ p ∈ P, p.Prime ∧ 3 < p) ∧
      ∀ W toll : ℕ → ℕ, (∀ x y : ℕ, x ≠ 0 → y ≠ 0 → W (x * y) = W x + W y) →
        (∀ p : ℕ, p.Prime → 3 < p → W (p + 1) + toll p = W p) →
        W (2 ^ a + 1) + W (3 ^ e + 1) = (a + 1) * W 2 + e * W 3 + ∑ p ∈ P, toll p) :
    e % 12 ≠ 6 := by
  intro he
  obtain ⟨W, hmul, hstep, hw5, hle⟩ := indicator_weight_le_one hP 5 (by norm_num) (by omega)
  have hd : 5 * 73 ∣ 3 ^ e + 1 :=
    (show 5 * 73 ∣ 3 ^ 6 + 1 from ⟨2, by norm_num⟩).trans (pow_add_one_dvd_of_mod he)
  have h19 : W 5 ≤ W 19 := W_prime_ge_of_dvd hmul hstep (by norm_num) (by omega) ⟨4, by norm_num⟩
  have h37 : W 19 ≤ W 37 := W_prime_ge_of_dvd hmul hstep (by norm_num) (by omega) ⟨2, by norm_num⟩
  have h73 : W 37 ≤ W 73 := W_prime_ge_of_dvd hmul hstep (by norm_num) (by omega) ⟨2, by norm_num⟩
  have hsum : W 5 + W 73 ≤ W (3 ^ e + 1) := W_mul_le_of_dvd hmul hd (Nat.succ_ne_zero _)
  omega

private lemma excl_e_8 {a e : ℕ}
    (hP : ∃ P : Finset ℕ, (∀ p ∈ P, p.Prime ∧ 3 < p) ∧
      ∀ W toll : ℕ → ℕ, (∀ x y : ℕ, x ≠ 0 → y ≠ 0 → W (x * y) = W x + W y) →
        (∀ p : ℕ, p.Prime → 3 < p → W (p + 1) + toll p = W p) →
        W (2 ^ a + 1) + W (3 ^ e + 1) = (a + 1) * W 2 + e * W 3 + ∑ p ∈ P, toll p) :
    e % 16 ≠ 8 := by
  intro he
  obtain ⟨W, hmul, hstep, hw7, hle⟩ := indicator_weight_le_one hP 7 (by norm_num) (by omega)
  have hd : 193 ∣ 3 ^ e + 1 :=
    (show 193 ∣ 3 ^ 8 + 1 from ⟨34, by norm_num⟩).trans (pow_add_one_dvd_of_mod he)
  have h97 : W 7 + W 7 ≤ W 97 :=
    W_prime_ge_two_of_sq_dvd hmul hstep (by norm_num) (by omega) ⟨2, by norm_num⟩
  have h193 : W 97 ≤ W 193 :=
    W_prime_ge_of_dvd hmul hstep (by norm_num) (by omega) ⟨2, by norm_num⟩
  have htot : W 193 ≤ W (3 ^ e + 1) := W_le_of_dvd hmul hd (Nat.succ_ne_zero _)
  omega

private lemma excl_e_9 {a e : ℕ}
    (hP : ∃ P : Finset ℕ, (∀ p ∈ P, p.Prime ∧ 3 < p) ∧
      ∀ W toll : ℕ → ℕ, (∀ x y : ℕ, x ≠ 0 → y ≠ 0 → W (x * y) = W x + W y) →
        (∀ p : ℕ, p.Prime → 3 < p → W (p + 1) + toll p = W p) →
        W (2 ^ a + 1) + W (3 ^ e + 1) = (a + 1) * W 2 + e * W 3 + ∑ p ∈ P, toll p) :
    e % 18 ≠ 9 := by
  intro he
  obtain ⟨W, hmul, hstep, hw19, hle⟩ := indicator_weight_le_one hP 19 (by norm_num) (by omega)
  have hd : 19 * 37 ∣ 3 ^ e + 1 :=
    (show 19 * 37 ∣ 3 ^ 9 + 1 from ⟨28, by norm_num⟩).trans (pow_add_one_dvd_of_mod he)
  have h37 : W 19 ≤ W 37 := W_prime_ge_of_dvd hmul hstep (by norm_num) (by omega) ⟨2, by norm_num⟩
  have hsum : W 19 + W 37 ≤ W (3 ^ e + 1) := W_mul_le_of_dvd hmul hd (Nat.succ_ne_zero _)
  omega

private lemma excl_e_10 {a e : ℕ}
    (hP : ∃ P : Finset ℕ, (∀ p ∈ P, p.Prime ∧ 3 < p) ∧
      ∀ W toll : ℕ → ℕ, (∀ x y : ℕ, x ≠ 0 → y ≠ 0 → W (x * y) = W x + W y) →
        (∀ p : ℕ, p.Prime → 3 < p → W (p + 1) + toll p = W p) →
        W (2 ^ a + 1) + W (3 ^ e + 1) = (a + 1) * W 2 + e * W 3 + ∑ p ∈ P, toll p) :
    e % 20 ≠ 10 := by
  intro he
  obtain ⟨W, hmul, _, hw5, hle⟩ := indicator_weight_le_one hP 5 (by norm_num) (by omega)
  have hd : 5 * 5 ∣ 3 ^ e + 1 :=
    (show 5 * 5 ∣ 3 ^ 10 + 1 from ⟨2362, by norm_num⟩).trans (pow_add_one_dvd_of_mod he)
  have hsum : W 5 + W 5 ≤ W (3 ^ e + 1) := W_mul_le_of_dvd hmul hd (Nat.succ_ne_zero _)
  omega

private lemma excl_e_12 {a e : ℕ}
    (hP : ∃ P : Finset ℕ, (∀ p ∈ P, p.Prime ∧ 3 < p) ∧
      ∀ W toll : ℕ → ℕ, (∀ x y : ℕ, x ≠ 0 → y ≠ 0 → W (x * y) = W x + W y) →
        (∀ p : ℕ, p.Prime → 3 < p → W (p + 1) + toll p = W p) →
        W (2 ^ a + 1) + W (3 ^ e + 1) = (a + 1) * W 2 + e * W 3 + ∑ p ∈ P, toll p) :
    e % 24 ≠ 12 := by
  intro he
  obtain ⟨W, hmul, hstep, hw7, hle⟩ := indicator_weight_le_one hP 7 (by norm_num) (by omega)
  have hd : 41 * 6481 ∣ 3 ^ e + 1 :=
    (show 41 * 6481 ∣ 3 ^ 12 + 1 from ⟨2, by norm_num⟩).trans (pow_add_one_dvd_of_mod he)
  have h41 : W 7 ≤ W 41 := W_prime_ge_of_dvd hmul hstep (by norm_num) (by omega) ⟨6, by norm_num⟩
  have h6481 : W 7 ≤ W 6481 :=
    W_prime_ge_of_dvd hmul hstep (by norm_num) (by omega) ⟨926, by norm_num⟩
  have hsum : W 41 + W 6481 ≤ W (3 ^ e + 1) := W_mul_le_of_dvd hmul hd (Nat.succ_ne_zero _)
  omega

private lemma excl_e_14 {a e : ℕ}
    (hP : ∃ P : Finset ℕ, (∀ p ∈ P, p.Prime ∧ 3 < p) ∧
      ∀ W toll : ℕ → ℕ, (∀ x y : ℕ, x ≠ 0 → y ≠ 0 → W (x * y) = W x + W y) →
        (∀ p : ℕ, p.Prime → 3 < p → W (p + 1) + toll p = W p) →
        W (2 ^ a + 1) + W (3 ^ e + 1) = (a + 1) * W 2 + e * W 3 + ∑ p ∈ P, toll p) :
    e % 28 ≠ 14 := by
  intro he
  obtain ⟨W, hmul, hstep, hw5, hle⟩ := indicator_weight_le_one hP 5 (by norm_num) (by omega)
  have hd : 5 * 29 ∣ 3 ^ e + 1 :=
    (show 5 * 29 ∣ 3 ^ 14 + 1 from ⟨32986, by norm_num⟩).trans (pow_add_one_dvd_of_mod he)
  have h29 : W 5 ≤ W 29 := W_prime_ge_of_dvd hmul hstep (by norm_num) (by omega) ⟨6, by norm_num⟩
  have hsum : W 5 + W 29 ≤ W (3 ^ e + 1) := W_mul_le_of_dvd hmul hd (Nat.succ_ne_zero _)
  omega

private lemma excl_e_15 {a e : ℕ}
    (hP : ∃ P : Finset ℕ, (∀ p ∈ P, p.Prime ∧ 3 < p) ∧
      ∀ W toll : ℕ → ℕ, (∀ x y : ℕ, x ≠ 0 → y ≠ 0 → W (x * y) = W x + W y) →
        (∀ p : ℕ, p.Prime → 3 < p → W (p + 1) + toll p = W p) →
        W (2 ^ a + 1) + W (3 ^ e + 1) = (a + 1) * W 2 + e * W 3 + ∑ p ∈ P, toll p) :
    e % 30 ≠ 15 := by
  intro he
  obtain ⟨W, hmul, hstep, hw31, hle⟩ := indicator_weight_le_one hP 31 (by norm_num) (by omega)
  have hd : 31 * 61 ∣ 3 ^ e + 1 :=
    (show 31 * 61 ∣ 3 ^ 15 + 1 from ⟨7588, by norm_num⟩).trans (pow_add_one_dvd_of_mod he)
  have h61 : W 31 ≤ W 61 := W_prime_ge_of_dvd hmul hstep (by norm_num) (by omega) ⟨2, by norm_num⟩
  have hsum : W 31 + W 61 ≤ W (3 ^ e + 1) := W_mul_le_of_dvd hmul hd (Nat.succ_ne_zero _)
  omega

private lemma excl_e_17 {a e : ℕ}
    (hP : ∃ P : Finset ℕ, (∀ p ∈ P, p.Prime ∧ 3 < p) ∧
      ∀ W toll : ℕ → ℕ, (∀ x y : ℕ, x ≠ 0 → y ≠ 0 → W (x * y) = W x + W y) →
        (∀ p : ℕ, p.Prime → 3 < p → W (p + 1) + toll p = W p) →
        W (2 ^ a + 1) + W (3 ^ e + 1) = (a + 1) * W 2 + e * W 3 + ∑ p ∈ P, toll p) :
    e % 34 ≠ 17 := by
  intro he
  obtain ⟨W, hmul, hstep, hw7, hle⟩ := indicator_weight_le_one hP 7 (by norm_num) (by omega)
  have hd : 103 * 307 ∣ 3 ^ e + 1 :=
    (show 103 * 307 ∣ 3 ^ 17 + 1 from ⟨4084, by norm_num⟩).trans (pow_add_one_dvd_of_mod he)
  have h13 : W 7 ≤ W 13 := W_prime_ge_of_dvd hmul hstep (by norm_num) (by omega) ⟨2, by norm_num⟩
  have h103 : W 13 ≤ W 103 := W_prime_ge_of_dvd hmul hstep (by norm_num) (by omega) ⟨8, by norm_num⟩
  have h307 : W 7 ≤ W 307 := W_prime_ge_of_dvd hmul hstep (by norm_num) (by omega) ⟨44, by norm_num⟩
  have hsum : W 103 + W 307 ≤ W (3 ^ e + 1) := W_mul_le_of_dvd hmul hd (Nat.succ_ne_zero _)
  omega

private lemma excl_e_21 {a e : ℕ}
    (hP : ∃ P : Finset ℕ, (∀ p ∈ P, p.Prime ∧ 3 < p) ∧
      ∀ W toll : ℕ → ℕ, (∀ x y : ℕ, x ≠ 0 → y ≠ 0 → W (x * y) = W x + W y) →
        (∀ p : ℕ, p.Prime → 3 < p → W (p + 1) + toll p = W p) →
        W (2 ^ a + 1) + W (3 ^ e + 1) = (a + 1) * W 2 + e * W 3 + ∑ p ∈ P, toll p) :
    e % 42 ≠ 21 := by
  intro he
  obtain ⟨W, hmul, _, hw7, hle⟩ := indicator_weight_le_one hP 7 (by norm_num) (by omega)
  have hd : 7 * 7 ∣ 3 ^ e + 1 :=
    (show 7 * 7 ∣ 3 ^ 21 + 1 from ⟨213476596, by norm_num⟩).trans (pow_add_one_dvd_of_mod he)
  have hsum : W 7 + W 7 ≤ W (3 ^ e + 1) := W_mul_le_of_dvd hmul hd (Nat.succ_ne_zero _)
  omega

private lemma excl_e_33 {a e : ℕ}
    (hP : ∃ P : Finset ℕ, (∀ p ∈ P, p.Prime ∧ 3 < p) ∧
      ∀ W toll : ℕ → ℕ, (∀ x y : ℕ, x ≠ 0 → y ≠ 0 → W (x * y) = W x + W y) →
        (∀ p : ℕ, p.Prime → 3 < p → W (p + 1) + toll p = W p) →
        W (2 ^ a + 1) + W (3 ^ e + 1) = (a + 1) * W 2 + e * W 3 + ∑ p ∈ P, toll p) :
    e % 66 ≠ 33 := by
  intro he
  obtain ⟨W, hmul, hstep, hw7, hle⟩ := indicator_weight_le_one hP 7 (by norm_num) (by omega)
  have hd : 7 * 661 ∣ 3 ^ e + 1 :=
    (show 7 * 661 ∣ 3 ^ 33 + 1 from ⟨1201439500012, by norm_num⟩).trans (pow_add_one_dvd_of_mod he)
  have h83 : W 7 ≤ W 83 := W_prime_ge_of_dvd hmul hstep (by norm_num) (by omega) ⟨12, by norm_num⟩
  have h331 : W 83 ≤ W 331 := W_prime_ge_of_dvd hmul hstep (by norm_num) (by omega) ⟨4, by norm_num⟩
  have h661 : W 331 ≤ W 661 := W_prime_ge_of_dvd hmul hstep (by norm_num) (by omega) ⟨2, by norm_num⟩
  have hsum : W 7 + W 661 ≤ W (3 ^ e + 1) := W_mul_le_of_dvd hmul hd (Nat.succ_ne_zero _)
  omega

private lemma excl_e_39 {a e : ℕ}
    (hP : ∃ P : Finset ℕ, (∀ p ∈ P, p.Prime ∧ 3 < p) ∧
      ∀ W toll : ℕ → ℕ, (∀ x y : ℕ, x ≠ 0 → y ≠ 0 → W (x * y) = W x + W y) →
        (∀ p : ℕ, p.Prime → 3 < p → W (p + 1) + toll p = W p) →
        W (2 ^ a + 1) + W (3 ^ e + 1) = (a + 1) * W 2 + e * W 3 + ∑ p ∈ P, toll p) :
    e % 78 ≠ 39 := by
  intro he
  obtain ⟨W, hmul, hstep, hw79, hle⟩ := indicator_weight_le_one hP 79 (by norm_num) (by omega)
  have hd : 79 * 157 ∣ 3 ^ e + 1 :=
    (show 79 * 157 ∣ 3 ^ 39 + 1 from ⟨326739913973956, by norm_num⟩).trans (pow_add_one_dvd_of_mod he)
  have h157 : W 79 ≤ W 157 := W_prime_ge_of_dvd hmul hstep (by norm_num) (by omega) ⟨2, by norm_num⟩
  have hsum : W 79 + W 157 ≤ W (3 ^ e + 1) := W_mul_le_of_dvd hmul hd (Nat.succ_ne_zero _)
  omega

private lemma new_e_exclusions {a e : ℕ}
    (hP : ∃ P : Finset ℕ, (∀ p ∈ P, p.Prime ∧ 3 < p) ∧
      ∀ W toll : ℕ → ℕ, (∀ x y : ℕ, x ≠ 0 → y ≠ 0 → W (x * y) = W x + W y) →
        (∀ p : ℕ, p.Prime → 3 < p → W (p + 1) + toll p = W p) →
        W (2 ^ a + 1) + W (3 ^ e + 1) = (a + 1) * W 2 + e * W 3 + ∑ p ∈ P, toll p) :
    ∀ d ∈ ({6, 8, 9, 10, 12, 14, 15, 17, 21, 33, 39} : Finset ℕ), e % (2 * d) ≠ d := by
  intro d hd
  fin_cases hd
  · exact excl_e_6 hP
  · exact excl_e_8 hP
  · exact excl_e_9 hP
  · exact excl_e_10 hP
  · exact excl_e_12 hP
  · exact excl_e_14 hP
  · exact excl_e_15 hP
  · exact excl_e_17 hP
  · exact excl_e_21 hP
  · exact excl_e_33 hP
  · exact excl_e_39 hP

private lemma cross_w5_of_e_mod4_eq2 {a e : ℕ}
    (hP : ∃ P : Finset ℕ, (∀ p ∈ P, p.Prime ∧ 3 < p) ∧
      ∀ W toll : ℕ → ℕ, (∀ x y : ℕ, x ≠ 0 → y ≠ 0 → W (x * y) = W x + W y) →
        (∀ p : ℕ, p.Prime → 3 < p → W (p + 1) + toll p = W p) →
        W (2 ^ a + 1) + W (3 ^ e + 1) = (a + 1) * W 2 + e * W 3 + ∑ p ∈ P, toll p)
    (he : e % 4 = 2) :
    a % 4 ≠ 2 ∧ a % 18 ≠ 9 ∧ a % 22 ≠ 11 := by
  obtain ⟨W, hmul, hstep, hw5, hle⟩ := indicator_weight_le_one hP 5 (by norm_num) (by omega)
  have he5 : W 5 ≤ W (3 ^ e + 1) :=
    W_le_of_dvd hmul ((show 5 ∣ 3 ^ 2 + 1 from ⟨2, by norm_num⟩).trans (pow_add_one_dvd_of_mod he))
      (Nat.succ_ne_zero _)
  refine ⟨?_, ?_, ?_⟩
  · intro ha
    have ha5 : W 5 ≤ W (2 ^ a + 1) :=
      W_le_of_dvd hmul ((show 5 ∣ 2 ^ 2 + 1 from ⟨1, by norm_num⟩).trans (pow_add_one_dvd_of_mod ha))
        (Nat.succ_ne_zero _)
    omega
  · intro ha
    have h19 : W 5 ≤ W 19 := W_prime_ge_of_dvd hmul hstep (by norm_num) (by omega) ⟨4, by norm_num⟩
    have ha19 : W 19 ≤ W (2 ^ a + 1) :=
      W_le_of_dvd hmul ((show 19 ∣ 2 ^ 9 + 1 from ⟨27, by norm_num⟩).trans (pow_add_one_dvd_of_mod ha))
        (Nat.succ_ne_zero _)
    omega
  · intro ha
    have h19 : W 5 ≤ W 19 := W_prime_ge_of_dvd hmul hstep (by norm_num) (by omega) ⟨4, by norm_num⟩
    have h683 : W 19 ≤ W 683 :=
      W_prime_ge_of_dvd hmul hstep (by norm_num) (by omega) ⟨36, by norm_num⟩
    have ha683 : W 683 ≤ W (2 ^ a + 1) :=
      W_le_of_dvd hmul ((show 683 ∣ 2 ^ 11 + 1 from ⟨3, by norm_num⟩).trans (pow_add_one_dvd_of_mod ha))
        (Nat.succ_ne_zero _)
    omega

private lemma cross_w7_of_e_w7 {a e : ℕ}
    (hP : ∃ P : Finset ℕ, (∀ p ∈ P, p.Prime ∧ 3 < p) ∧
      ∀ W toll : ℕ → ℕ, (∀ x y : ℕ, x ≠ 0 → y ≠ 0 → W (x * y) = W x + W y) →
        (∀ p : ℕ, p.Prime → 3 < p → W (p + 1) + toll p = W p) →
        W (2 ^ a + 1) + W (3 ^ e + 1) = (a + 1) * W 2 + e * W 3 + ∑ p ∈ P, toll p)
    (he : e % 6 = 3 ∨ e % 8 = 4) :
    a % 12 ≠ 6 ∧ a % 30 ≠ 15 ∧ a % 32 ≠ 16 := by
  obtain ⟨W, hmul, hstep, hw7, hle⟩ := indicator_weight_le_one hP 7 (by norm_num) (by omega)
  have he7 : W 7 ≤ W (3 ^ e + 1) := by
    rcases he with he6 | he8
    · exact W_le_of_dvd hmul
        ((show 7 ∣ 3 ^ 3 + 1 from ⟨4, by norm_num⟩).trans (pow_add_one_dvd_of_mod he6))
        (Nat.succ_ne_zero _)
    · have h41 : W 7 ≤ W 41 :=
        W_prime_ge_of_dvd hmul hstep (by norm_num) (by omega) ⟨6, by norm_num⟩
      have he41 : W 41 ≤ W (3 ^ e + 1) :=
        W_le_of_dvd hmul
          ((show 41 ∣ 3 ^ 4 + 1 from ⟨2, by norm_num⟩).trans (pow_add_one_dvd_of_mod he8))
          (Nat.succ_ne_zero _)
      omega
  refine ⟨?_, ?_, ?_⟩
  · intro ha
    have h13 : W 7 ≤ W 13 := W_prime_ge_of_dvd hmul hstep (by norm_num) (by omega) ⟨2, by norm_num⟩
    have ha13 : W 13 ≤ W (2 ^ a + 1) :=
      W_le_of_dvd hmul ((show 13 ∣ 2 ^ 6 + 1 from ⟨5, by norm_num⟩).trans (pow_add_one_dvd_of_mod ha))
        (Nat.succ_ne_zero _)
    omega
  · intro ha
    have h83 : W 7 ≤ W 83 := W_prime_ge_of_dvd hmul hstep (by norm_num) (by omega) ⟨12, by norm_num⟩
    have h331 : W 83 ≤ W 331 :=
      W_prime_ge_of_dvd hmul hstep (by norm_num) (by omega) ⟨4, by norm_num⟩
    have ha331 : W 331 ≤ W (2 ^ a + 1) :=
      W_le_of_dvd hmul ((show 331 ∣ 2 ^ 15 + 1 from ⟨99, by norm_num⟩).trans (pow_add_one_dvd_of_mod ha))
        (Nat.succ_ne_zero _)
    omega
  · intro ha
    have h83 : W 7 ≤ W 83 := W_prime_ge_of_dvd hmul hstep (by norm_num) (by omega) ⟨12, by norm_num⟩
    have h331 : W 83 ≤ W 331 :=
      W_prime_ge_of_dvd hmul hstep (by norm_num) (by omega) ⟨4, by norm_num⟩
    have h65537 : W 331 ≤ W 65537 :=
      W_prime_ge_of_dvd hmul hstep (by norm_num) (by omega) ⟨198, by norm_num⟩
    have ha65537 : W 65537 ≤ W (2 ^ a + 1) :=
      W_le_of_dvd hmul ((show 65537 ∣ 2 ^ 16 + 1 from ⟨1, by norm_num⟩).trans (pow_add_one_dvd_of_mod ha))
        (Nat.succ_ne_zero _)
    omega

/-- Odd-exponent branch `e % 2 = 1` with all primitive `W_q`-descendant exclusions and `W_7` cross-couplings. -/
def H1 : Prop :=
  ∃ B : ℕ, ∀ a e : ℕ, 0 < a → 800 < e → e % 2 = 1 →
    (∀ d ∈ ({502, 503, 508, 509, 512, 514, 521, 523, 524, 526, 538, 541, 542, 547, 548, 554, 556, 557,
        562, 563, 566, 569, 571, 586, 587, 593, 596, 599, 601, 604, 607, 613, 614, 617, 619,
        622, 626, 628, 631, 634, 641, 643, 647, 652, 653, 659, 661, 662, 668, 673, 674, 677,
        683, 691, 692, 694, 698, 701, 706, 709, 716, 718, 719, 724, 727, 733, 734, 739, 743,
        746, 751, 757, 758, 761, 766, 769, 772, 773, 778, 787, 788, 794, 796, 797} : Finset ℕ),
      e % (2 * d) ≠ d) →
    (∀ d ∈ ({6, 8, 9, 10, 12, 14, 15, 17, 21, 33, 39} : Finset ℕ), e % (2 * d) ≠ d) →
    (∀ d ∈ ({10, 12, 14, 18, 20, 22, 24, 25, 26, 27, 28, 29, 32, 33, 34, 35, 37, 38, 39, 45, 46, 48,
        51, 52, 55, 56, 57, 59, 62, 63, 64, 65, 67, 68, 69, 74, 76, 77, 80, 82, 83, 85, 86, 91,
        94, 95, 97, 106, 112, 115, 116, 118, 119, 121, 122, 123, 124, 131, 133, 134, 141, 142,
        143, 146, 147, 149, 152, 155, 157} : Finset ℕ),
      a % (2 * d) ≠ d) →
    (e % 6 = 3 → a % 12 ≠ 6 ∧ a % 30 ≠ 15 ∧ a % 32 ≠ 16) →
    Nat.gcd e (3 ^ e + 1) = Nat.gcd e 2 →
    Nat.gcd a (2 ^ a + 1) = (if Odd a then 3 ^ padicValNat 3 a else 1) →
    (∃ P : Finset ℕ, (∀ p ∈ P, p.Prime ∧ 3 < p) ∧
      ∀ W toll : ℕ → ℕ, (∀ x y : ℕ, x ≠ 0 → y ≠ 0 → W (x * y) = W x + W y) →
        (∀ p : ℕ, p.Prime → 3 < p → W (p + 1) + toll p = W p) →
        W (2 ^ a + 1) + W (3 ^ e + 1) = (a + 1) * W 2 + e * W 3 + ∑ p ∈ P, toll p) →
    ∀ U : ℕ → ℕ, U 2 = 1 → U 3 = 0 →
      (∀ x y : ℕ, x ≠ 0 → y ≠ 0 → U (x * y) = U x + U y) →
      (∀ p : ℕ, p.Prime → 3 < p → U (p + 1) = U p) →
      U (2 ^ a + 1) ≤ B

/-- Singly-even branch `e % 4 = 2`, forbidding `3, 5, 7 | e` and `a % 4 = 2, a % 18 = 9, a % 22 = 11` via `W_5`. -/
def H2 : Prop :=
  ∃ B : ℕ, ∀ a e : ℕ, 0 < a → 800 < e → e % 4 = 2 →
    ¬ 3 ∣ e → ¬ 5 ∣ e → ¬ 7 ∣ e →
    a % 4 ≠ 2 → a % 18 ≠ 9 → a % 22 ≠ 11 →
    (∀ d ∈ ({502, 503, 508, 509, 512, 514, 521, 523, 524, 526, 538, 541, 542, 547, 548, 554, 556, 557,
        562, 563, 566, 569, 571, 586, 587, 593, 596, 599, 601, 604, 607, 613, 614, 617, 619,
        622, 626, 628, 631, 634, 641, 643, 647, 652, 653, 659, 661, 662, 668, 673, 674, 677,
        683, 691, 692, 694, 698, 701, 706, 709, 716, 718, 719, 724, 727, 733, 734, 739, 743,
        746, 751, 757, 758, 761, 766, 769, 772, 773, 778, 787, 788, 794, 796, 797} : Finset ℕ),
      e % (2 * d) ≠ d) →
    (∀ d ∈ ({10, 12, 14, 18, 20, 22, 24, 25, 26, 27, 28, 29, 32, 33, 34, 35, 37, 38, 39, 45, 46, 48,
        51, 52, 55, 56, 57, 59, 62, 63, 64, 65, 67, 68, 69, 74, 76, 77, 80, 82, 83, 85, 86, 91,
        94, 95, 97, 106, 112, 115, 116, 118, 119, 121, 122, 123, 124, 131, 133, 134, 141, 142,
        143, 146, 147, 149, 152, 155, 157} : Finset ℕ),
      a % (2 * d) ≠ d) →
    Nat.gcd e (3 ^ e + 1) = Nat.gcd e 2 →
    Nat.gcd a (2 ^ a + 1) = (if Odd a then 3 ^ padicValNat 3 a else 1) →
    (∃ P : Finset ℕ, (∀ p ∈ P, p.Prime ∧ 3 < p) ∧
      ∀ W toll : ℕ → ℕ, (∀ x y : ℕ, x ≠ 0 → y ≠ 0 → W (x * y) = W x + W y) →
        (∀ p : ℕ, p.Prime → 3 < p → W (p + 1) + toll p = W p) →
        W (2 ^ a + 1) + W (3 ^ e + 1) = (a + 1) * W 2 + e * W 3 + ∑ p ∈ P, toll p) →
    ∀ U : ℕ → ℕ, U 2 = 1 → U 3 = 0 →
      (∀ x y : ℕ, x ≠ 0 → y ≠ 0 → U (x * y) = U x + U y) →
      (∀ p : ℕ, p.Prime → 3 < p → U (p + 1) = U p) →
      U (2 ^ a + 1) ≤ B

/-- Doubly-even branch `e % 8 = 4`, forbidding `3 | e` and `a % 12 = 6, a % 30 = 15, a % 32 = 16` via `W_7`. -/
def H3 : Prop :=
  ∃ B : ℕ, ∀ a e : ℕ, 0 < a → 800 < e → e % 8 = 4 →
    ¬ 3 ∣ e →
    a % 12 ≠ 6 → a % 30 ≠ 15 → a % 32 ≠ 16 →
    (∀ d ∈ ({502, 503, 508, 509, 512, 514, 521, 523, 524, 526, 538, 541, 542, 547, 548, 554, 556, 557,
        562, 563, 566, 569, 571, 586, 587, 593, 596, 599, 601, 604, 607, 613, 614, 617, 619,
        622, 626, 628, 631, 634, 641, 643, 647, 652, 653, 659, 661, 662, 668, 673, 674, 677,
        683, 691, 692, 694, 698, 701, 706, 709, 716, 718, 719, 724, 727, 733, 734, 739, 743,
        746, 751, 757, 758, 761, 766, 769, 772, 773, 778, 787, 788, 794, 796, 797} : Finset ℕ),
      e % (2 * d) ≠ d) →
    (∀ d ∈ ({10, 12, 14, 18, 20, 22, 24, 25, 26, 27, 28, 29, 32, 33, 34, 35, 37, 38, 39, 45, 46, 48,
        51, 52, 55, 56, 57, 59, 62, 63, 64, 65, 67, 68, 69, 74, 76, 77, 80, 82, 83, 85, 86, 91,
        94, 95, 97, 106, 112, 115, 116, 118, 119, 121, 122, 123, 124, 131, 133, 134, 141, 142,
        143, 146, 147, 149, 152, 155, 157} : Finset ℕ),
      a % (2 * d) ≠ d) →
    Nat.gcd e (3 ^ e + 1) = Nat.gcd e 2 →
    Nat.gcd a (2 ^ a + 1) = (if Odd a then 3 ^ padicValNat 3 a else 1) →
    (∃ P : Finset ℕ, (∀ p ∈ P, p.Prime ∧ 3 < p) ∧
      ∀ W toll : ℕ → ℕ, (∀ x y : ℕ, x ≠ 0 → y ≠ 0 → W (x * y) = W x + W y) →
        (∀ p : ℕ, p.Prime → 3 < p → W (p + 1) + toll p = W p) →
        W (2 ^ a + 1) + W (3 ^ e + 1) = (a + 1) * W 2 + e * W 3 + ∑ p ∈ P, toll p) →
    ∀ U : ℕ → ℕ, U 2 = 1 → U 3 = 0 →
      (∀ x y : ℕ, x ≠ 0 → y ≠ 0 → U (x * y) = U x + U y) →
      (∀ p : ℕ, p.Prime → 3 < p → U (p + 1) = U p) →
      U (2 ^ a + 1) ≤ B

/-- High 2-adic branch `16 | e` (the `e % 16 = 8` case is eliminated by `W_7` on `193 -> 97 -> 7^2`). -/
def H4 : Prop :=
  ∃ B : ℕ, ∀ a e : ℕ, 0 < a → 800 < e → 16 ∣ e →
    (∀ d ∈ ({502, 503, 508, 509, 512, 514, 521, 523, 524, 526, 538, 541, 542, 547, 548, 554, 556, 557,
        562, 563, 566, 569, 571, 586, 587, 593, 596, 599, 601, 604, 607, 613, 614, 617, 619,
        622, 626, 628, 631, 634, 641, 643, 647, 652, 653, 659, 661, 662, 668, 673, 674, 677,
        683, 691, 692, 694, 698, 701, 706, 709, 716, 718, 719, 724, 727, 733, 734, 739, 743,
        746, 751, 757, 758, 761, 766, 769, 772, 773, 778, 787, 788, 794, 796, 797} : Finset ℕ),
      e % (2 * d) ≠ d) →
    (∀ d ∈ ({10, 12, 14, 18, 20, 22, 24, 25, 26, 27, 28, 29, 32, 33, 34, 35, 37, 38, 39, 45, 46, 48,
        51, 52, 55, 56, 57, 59, 62, 63, 64, 65, 67, 68, 69, 74, 76, 77, 80, 82, 83, 85, 86, 91,
        94, 95, 97, 106, 112, 115, 116, 118, 119, 121, 122, 123, 124, 131, 133, 134, 141, 142,
        143, 146, 147, 149, 152, 155, 157} : Finset ℕ),
      a % (2 * d) ≠ d) →
    Nat.gcd e (3 ^ e + 1) = Nat.gcd e 2 →
    Nat.gcd a (2 ^ a + 1) = (if Odd a then 3 ^ padicValNat 3 a else 1) →
    (∃ P : Finset ℕ, (∀ p ∈ P, p.Prime ∧ 3 < p) ∧
      ∀ W toll : ℕ → ℕ, (∀ x y : ℕ, x ≠ 0 → y ≠ 0 → W (x * y) = W x + W y) →
        (∀ p : ℕ, p.Prime → 3 < p → W (p + 1) + toll p = W p) →
        W (2 ^ a + 1) + W (3 ^ e + 1) = (a + 1) * W 2 + e * W 3 + ∑ p ∈ P, toll p) →
    ∀ U : ℕ → ℕ, U 2 = 1 → U 3 = 0 →
      (∀ x y : ℕ, x ≠ 0 → y ≠ 0 → U (x * y) = U x + U y) →
      (∀ p : ℕ, p.Prime → 3 < p → U (p + 1) = U p) →
      U (2 ^ a + 1) ≤ B

theorem main : H1 → H2 → H3 → H4 →
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R3.H1 := by
  rintro ⟨B1, h1⟩ ⟨B2, h2⟩ ⟨B3, h3⟩ ⟨B4, h4⟩
  refine ⟨max (max B1 B2) (max B3 B4), ?_⟩
  intro a e ha he hExE hExA hge hga hP U hu2 hu3 hum hus
  have hNewE := new_e_exclusions hP
  have hne8 : e % 16 ≠ 8 := excl_e_8 hP
  by_cases hodd : e % 2 = 1
  · have hc7 : e % 6 = 3 → a % 12 ≠ 6 ∧ a % 30 ≠ 15 ∧ a % 32 ≠ 16 :=
      fun he6 => cross_w7_of_e_w7 hP (Or.inl he6)
    have hb := h1 a e ha he hodd hExE hNewE hExA hc7 hge hga hP U hu2 hu3 hum hus
    exact hb.trans (le_trans (le_max_left B1 B2) (le_max_left _ _))
  · by_cases hmod4 : e % 4 = 2
    · have hnd3 : ¬ 3 ∣ e := by
        intro h3
        have h6 : e % 12 = 6 := by omega
        exact excl_e_6 hP h6
      have hnd5 : ¬ 5 ∣ e := by
        intro h5
        have h10 : e % 20 = 10 := by omega
        exact excl_e_10 hP h10
      have hnd7 : ¬ 7 ∣ e := by
        intro h7
        have h14 : e % 28 = 14 := by omega
        exact excl_e_14 hP h14
      obtain ⟨ha4, ha18, ha22⟩ := cross_w5_of_e_mod4_eq2 hP hmod4
      have hb := h2 a e ha he hmod4 hnd3 hnd5 hnd7 ha4 ha18 ha22 hExE hExA hge hga hP U hu2 hu3 hum hus
      exact hb.trans (le_trans (le_max_right B1 B2) (le_max_left _ _))
    · by_cases hmod8 : e % 8 = 4
      · have hnd3 : ¬ 3 ∣ e := by
          intro h3
          have h12 : e % 24 = 12 := by omega
          exact excl_e_12 hP h12
        obtain ⟨ha12, ha30, ha32⟩ := cross_w7_of_e_w7 hP (Or.inr hmod8)
        have hb := h3 a e ha he hmod8 hnd3 ha12 ha30 ha32 hExE hExA hge hga hP U hu2 hu3 hum hus
        exact hb.trans (le_trans (le_max_left B3 B4) (le_max_right _ _))
      · have h16 : 16 ∣ e := by
          have : e % 16 = 0 := by omega
          exact Nat.dvd_of_mod_eq_zero this
        have hb := h4 a e ha he h16 hExE hExA hge hga hP U hu2 hu3 hum hus
        exact hb.trans (le_trans (le_max_right B3 B4) (le_max_right _ _))

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R3_H1_R1
