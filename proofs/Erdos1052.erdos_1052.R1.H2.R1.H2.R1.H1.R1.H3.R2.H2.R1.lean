import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H3_R2

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H3.R2.H2.R1 of step Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H3.R2.H2
-- Credit: @cole-dexter

/-!
# Fermat-layer elimination and residual Euler-product reduction for the singleton 607 branch

In the singleton-repeated-prime 607 branch (S = {z}, 256 | v_2(n), z | F_k with k >= 8),
we formalize:
1. The exact six-prime residual Euler-product identity:
   prod_{p in n.primeFactors \ {3, 5, 7, 19, 31, 607}} (1 + 1 / p^(v_p(n))) = 131719 / 131072.
2. Uniqueness of odd 2-mod-3 divisors other than 5 (every such prime dividing n equals z),
   yielding a primality-free two-coprime-factor obstruction for Fermat layers.
3. Complete elimination of ten Fermat layers directly in Lean:
   - k = 9, 11, 12, 13, 18, 19 via two coprime 2-mod-3 divisors of F_k (no primality proofs),
   - k = 10, 15, 16, 17 via single 1-mod-3 Lucas-certified prime factors forcing a repeated
     1-mod-3 prime (contradicting S = {z} with z % 3 = 2),
   - k = 8 via z = 1238926361552897 >= 400000000000.

This splits the remaining target into three sharply separated finite tasks:
- H1: uniform large-repeated-prime Euler-product exclusion (z >= 400000000000),
- H2: the isolated layer k = 14 with z < 400000000000,
- H3: high layers k >= 20 with z < 400000000000 (at most 31,789 progression entries
  z = 4194305 + 12582912 * j, containing only z = 167772161 at k = 23).
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H3_R2_H2_R1

open OMA.R_Erdos1052_erdos_1052_R1 (sum_udiv_of_isUnitaryPerfect sum_udiv_eq_prod)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H3_R2
  (component_divisor next_prime no_second_source no_second_five power_divides
   lift_power_of_two lucas_certificate)

/-- Uniform large-repeated-prime Euler-product exclusion (z >= 400000000000). -/
def H1 : Prop :=
  ∀ n z : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime → p ≠ 2 → p ≠ z → ¬ p ^ 2 ∣ n) →
    z.Prime → 400000000000 ≤ z → z ∣ n → z ^ 2 ∣ n → Even (n.factorization z) →
    256 ∣ padicValNat 2 n → padicValNat 2 n ≠ 0 →
    3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n → 31 ∣ n → 607 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 152 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31) →
    (∏ p ∈ n.primeFactors \ {3, 5, 7, 19, 31, 607},
      (1 + 1 / ((p : ℚ) ^ n.factorization p))) = 131719 / 131072 →
    False

/-- Isolated Fermat layer k = 14 below the uniform Euler-product threshold. -/
def H2 : Prop :=
  ∀ n t z : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime → p ≠ 2 → p ≠ z → ¬ p ^ 2 ∣ n) →
    z.Prime → 2100 ≤ z → z < 400000000000 → z % 3 = 2 → z ^ 2 ∣ n →
    Odd t → padicValNat 2 n = 2 ^ 14 * t →
    z ∣ Nat.fermatNumber 14 → 2 ^ 16 ∣ z - 1 →
    3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n → 31 ∣ n → 607 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 152 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31) →
    False

/-- High Fermat layers k >= 20 below the uniform Euler-product threshold. -/
def H3 : Prop :=
  ∀ n k t z : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime → p ≠ 2 → p ≠ z → ¬ p ^ 2 ∣ n) →
    z.Prime → 2100 ≤ z → z < 400000000000 → z % 3 = 2 → z ^ 2 ∣ n →
    Even (n.factorization z) →
    20 ≤ k → Odd t → padicValNat 2 n = 2 ^ k * t →
    z ∣ Nat.fermatNumber k → 2 ^ (k + 2) ∣ z - 1 →
    3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n → 31 ∣ n → 607 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 152 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31) →
    (∏ p ∈ n.primeFactors \ {3, 5, 7, 19, 31, 607},
      (1 + 1 / ((p : ℚ) ^ n.factorization p))) = 131719 / 131072 →
    False

/-- One repeated-squaring step in ZMod p for 2^(2^k). -/
lemma sq_step {p k a b : ℕ} (h : (2 : ZMod p) ^ (2 ^ k) = (a : ZMod p))
    (hsq : (a * a) % p = b) : (2 : ZMod p) ^ (2 ^ (k + 1)) = (b : ZMod p) := by
  rw [pow_succ, pow_mul, h, sq, ← Nat.cast_mul, ← ZMod.natCast_mod, hsq]

/-- Divisibility of a Fermat number from 2^(2^k) = p - 1 in ZMod p. -/
lemma dvd_fermat_of_neg_one {p k : ℕ}
    (h : (2 : ZMod p) ^ (2 ^ k) = ((p - 1 : ℕ) : ZMod p)) (hp : 1 ≤ p) :
    p ∣ Nat.fermatNumber k := by
  rw [Nat.fermatNumber, ← ZMod.natCast_eq_zero_iff]
  push_cast
  rw [h]
  have hsum : ((p - 1 : ℕ) : ZMod p) + 1 = ((p : ℕ) : ZMod p) := by
    have : p - 1 + 1 = p := by omega
    calc
      ((p - 1 : ℕ) : ZMod p) + 1 = ((p - 1 : ℕ) : ZMod p) + ((1 : ℕ) : ZMod p) := by simp
      _ = ((p - 1 + 1 : ℕ) : ZMod p) := (Nat.cast_add (p - 1) 1).symm
      _ = ((p : ℕ) : ZMod p) := by rw [this]
  rw [hsum, ZMod.natCast_self]

lemma prime_3853149761 : Nat.Prime 3853149761 := by
  apply lucas_certificate (a := 6) [(2, 6), (5, 1), (719, 1), (16747, 1)] (by decide)
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · norm_num only [Nat.reduceSub]
    reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    all_goals
      norm_num only [Prod.fst, Nat.reduceSub, Nat.reduceDiv]
      reduce_mod_char
      decide

lemma prime_1238926361552897 : Nat.Prime 1238926361552897 := by
  apply lucas_certificate (a := 3) [(2, 11), (157, 1), (3853149761, 1)] (by decide)
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · norm_num
    · norm_num
    · exact prime_3853149761
  · norm_num only [Nat.reduceSub]
    reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    all_goals
      norm_num only [Prod.fst, Nat.reduceSub, Nat.reduceDiv]
      reduce_mod_char
      decide

lemma prime_6487031809 : Nat.Prime 6487031809 := by
  apply lucas_certificate (a := 7) [(2, 14), (3, 2), (29, 1), (37, 1), (41, 1)] (by decide)
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · norm_num only [Nat.reduceSub]
    reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl
    all_goals
      norm_num only [Prod.fst, Nat.reduceSub, Nat.reduceDiv]
      reduce_mod_char
      decide

lemma prime_1214251009 : Nat.Prime 1214251009 := by
  apply lucas_certificate (a := 7) [(2, 21), (3, 1), (193, 1)] (by decide)
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · norm_num only [Nat.reduceSub]
    reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    all_goals
      norm_num only [Prod.fst, Nat.reduceSub, Nat.reduceDiv]
      reduce_mod_char
      decide

lemma prime_825753601 : Nat.Prime 825753601 := by
  apply lucas_certificate (a := 23) [(2, 19), (3, 2), (5, 2), (7, 1)] (by decide)
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · norm_num only [Nat.reduceSub]
    reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    all_goals
      norm_num only [Prod.fst, Nat.reduceSub, Nat.reduceDiv]
      reduce_mod_char
      decide

lemma prime_2821517 : Nat.Prime 2821517 := by
  apply lucas_certificate (a := 2) [(2, 2), (449, 1), (1571, 1)] (by decide)
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · norm_num only [Nat.reduceSub]
    reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    all_goals
      norm_num only [Prod.fst, Nat.reduceSub, Nat.reduceDiv]
      reduce_mod_char
      decide

lemma prime_31065037602817 : Nat.Prime 31065037602817 := by
  apply lucas_certificate (a := 5) [(2, 19), (3, 1), (7, 1), (2821517, 1)] (by decide)
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · exact prime_2821517
  · norm_num only [Nat.reduceSub]
    reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    all_goals
      norm_num only [Prod.fst, Nat.reduceSub, Nat.reduceDiv]
      reduce_mod_char
      decide

lemma dvd_F8_1238926361552897 : 1238926361552897 ∣ Nat.fermatNumber 8 := by
  apply dvd_fermat_of_neg_one (p := 1238926361552897) (k := 8) ?_ (by decide)
  have h0 : (2 : ZMod 1238926361552897) ^ (2 ^ 0) = ((2 : ℕ) : ZMod 1238926361552897) := by simp
  have h1 := sq_step (p := 1238926361552897) (k := 0) (a := 2) (b := 4) h0 (by decide)
  have h2 := sq_step (p := 1238926361552897) (k := 1) (a := 4) (b := 16) h1 (by decide)
  have h3 := sq_step (p := 1238926361552897) (k := 2) (a := 16) (b := 256) h2 (by decide)
  have h4 := sq_step (p := 1238926361552897) (k := 3) (a := 256) (b := 65536) h3 (by decide)
  have h5 := sq_step (p := 1238926361552897) (k := 4) (a := 65536) (b := 4294967296) h4 (by decide)
  have h6 := sq_step (p := 1238926361552897) (k := 5) (a := 4294967296) (b := 369476548468183) h5 (by decide)
  have h7 := sq_step (p := 1238926361552897) (k := 6) (a := 369476548468183) (b := 536649842807837) h6 (by decide)
  have h8 := sq_step (p := 1238926361552897) (k := 7) (a := 536649842807837) (b := 1238926361552896) h7 (by decide)
  simpa using h8

lemma dvd_F9_2424833 : 2424833 ∣ Nat.fermatNumber 9 := by
  apply dvd_fermat_of_neg_one (p := 2424833) (k := 9) ?_ (by decide)
  have h0 : (2 : ZMod 2424833) ^ (2 ^ 0) = ((2 : ℕ) : ZMod 2424833) := by simp
  have h1 := sq_step (p := 2424833) (k := 0) (a := 2) (b := 4) h0 (by decide)
  have h2 := sq_step (p := 2424833) (k := 1) (a := 4) (b := 16) h1 (by decide)
  have h3 := sq_step (p := 2424833) (k := 2) (a := 16) (b := 256) h2 (by decide)
  have h4 := sq_step (p := 2424833) (k := 3) (a := 256) (b := 65536) h3 (by decide)
  have h5 := sq_step (p := 2424833) (k := 4) (a := 65536) (b := 588053) h4 (by decide)
  have h6 := sq_step (p := 2424833) (k := 5) (a := 588053) (b := 896679) h5 (by decide)
  have h7 := sq_step (p := 2424833) (k := 6) (a := 896679) (b := 2253235) h6 (by decide)
  have h8 := sq_step (p := 2424833) (k := 7) (a := 2253235) (b := 1126485) h7 (by decide)
  have h9 := sq_step (p := 2424833) (k := 8) (a := 1126485) (b := 2424832) h8 (by decide)
  simpa using h9

lemma dvd_F9_f2 : 7455602825647884208337395736200454918783366342657 ∣ Nat.fermatNumber 9 := by
  apply dvd_fermat_of_neg_one (p := 7455602825647884208337395736200454918783366342657) (k := 9) ?_ (by decide)
  have h0 : (2 : ZMod 7455602825647884208337395736200454918783366342657) ^ (2 ^ 0) = ((2 : ℕ) : ZMod 7455602825647884208337395736200454918783366342657) := by simp
  have h1 := sq_step (p := 7455602825647884208337395736200454918783366342657) (k := 0) (a := 2) (b := 4) h0 (by decide)
  have h2 := sq_step (p := 7455602825647884208337395736200454918783366342657) (k := 1) (a := 4) (b := 16) h1 (by decide)
  have h3 := sq_step (p := 7455602825647884208337395736200454918783366342657) (k := 2) (a := 16) (b := 256) h2 (by decide)
  have h4 := sq_step (p := 7455602825647884208337395736200454918783366342657) (k := 3) (a := 256) (b := 65536) h3 (by decide)
  have h5 := sq_step (p := 7455602825647884208337395736200454918783366342657) (k := 4) (a := 65536) (b := 4294967296) h4 (by decide)
  have h6 := sq_step (p := 7455602825647884208337395736200454918783366342657) (k := 5) (a := 4294967296) (b := 18446744073709551616) h5 (by decide)
  have h7 := sq_step (p := 7455602825647884208337395736200454918783366342657) (k := 6) (a := 18446744073709551616) (b := 340282366920938463463374607431768211456) h6 (by decide)
  have h8 := sq_step (p := 7455602825647884208337395736200454918783366342657) (k := 7) (a := 340282366920938463463374607431768211456) (b := 7269532623614071092258058543823933517401990161470) h7 (by decide)
  have h9 := sq_step (p := 7455602825647884208337395736200454918783366342657) (k := 8) (a := 7269532623614071092258058543823933517401990161470) (b := 7455602825647884208337395736200454918783366342656) h8 (by decide)
  simpa using h9

lemma dvd_F10_6487031809 : 6487031809 ∣ Nat.fermatNumber 10 := by
  apply dvd_fermat_of_neg_one (p := 6487031809) (k := 10) ?_ (by decide)
  have h0 : (2 : ZMod 6487031809) ^ (2 ^ 0) = ((2 : ℕ) : ZMod 6487031809) := by simp
  have h1 := sq_step (p := 6487031809) (k := 0) (a := 2) (b := 4) h0 (by decide)
  have h2 := sq_step (p := 6487031809) (k := 1) (a := 4) (b := 16) h1 (by decide)
  have h3 := sq_step (p := 6487031809) (k := 2) (a := 16) (b := 256) h2 (by decide)
  have h4 := sq_step (p := 6487031809) (k := 3) (a := 256) (b := 65536) h3 (by decide)
  have h5 := sq_step (p := 6487031809) (k := 4) (a := 65536) (b := 4294967296) h4 (by decide)
  have h6 := sq_step (p := 6487031809) (k := 5) (a := 4294967296) (b := 5270345414) h5 (by decide)
  have h7 := sq_step (p := 6487031809) (k := 6) (a := 5270345414) (b := 6215265871) h6 (by decide)
  have h8 := sq_step (p := 6487031809) (k := 7) (a := 6215265871) (b := 6133425661) h7 (by decide)
  have h9 := sq_step (p := 6487031809) (k := 8) (a := 6133425661) (b := 3318068028) h8 (by decide)
  have h10 := sq_step (p := 6487031809) (k := 9) (a := 3318068028) (b := 6487031808) h9 (by decide)
  simpa using h10

lemma dvd_F11_974849 : 974849 ∣ Nat.fermatNumber 11 := by
  apply dvd_fermat_of_neg_one (p := 974849) (k := 11) ?_ (by decide)
  have h0 : (2 : ZMod 974849) ^ (2 ^ 0) = ((2 : ℕ) : ZMod 974849) := by simp
  have h1 := sq_step (p := 974849) (k := 0) (a := 2) (b := 4) h0 (by decide)
  have h2 := sq_step (p := 974849) (k := 1) (a := 4) (b := 16) h1 (by decide)
  have h3 := sq_step (p := 974849) (k := 2) (a := 16) (b := 256) h2 (by decide)
  have h4 := sq_step (p := 974849) (k := 3) (a := 256) (b := 65536) h3 (by decide)
  have h5 := sq_step (p := 974849) (k := 4) (a := 65536) (b := 757451) h4 (by decide)
  have h6 := sq_step (p := 974849) (k := 5) (a := 757451) (b := 236035) h5 (by decide)
  have h7 := sq_step (p := 974849) (k := 6) (a := 236035) (b := 875724) h6 (by decide)
  have h8 := sq_step (p := 974849) (k := 7) (a := 875724) (b := 262554) h7 (by decide)
  have h9 := sq_step (p := 974849) (k := 8) (a := 262554) (b := 105579) h8 (by decide)
  have h10 := sq_step (p := 974849) (k := 9) (a := 105579) (b := 501775) h9 (by decide)
  have h11 := sq_step (p := 974849) (k := 10) (a := 501775) (b := 974848) h10 (by decide)
  simpa using h11

lemma dvd_F11_f4 : 3560841906445833920513 ∣ Nat.fermatNumber 11 := by
  apply dvd_fermat_of_neg_one (p := 3560841906445833920513) (k := 11) ?_ (by decide)
  have h0 : (2 : ZMod 3560841906445833920513) ^ (2 ^ 0) = ((2 : ℕ) : ZMod 3560841906445833920513) := by simp
  have h1 := sq_step (p := 3560841906445833920513) (k := 0) (a := 2) (b := 4) h0 (by decide)
  have h2 := sq_step (p := 3560841906445833920513) (k := 1) (a := 4) (b := 16) h1 (by decide)
  have h3 := sq_step (p := 3560841906445833920513) (k := 2) (a := 16) (b := 256) h2 (by decide)
  have h4 := sq_step (p := 3560841906445833920513) (k := 3) (a := 256) (b := 65536) h3 (by decide)
  have h5 := sq_step (p := 3560841906445833920513) (k := 4) (a := 65536) (b := 4294967296) h4 (by decide)
  have h6 := sq_step (p := 3560841906445833920513) (k := 5) (a := 4294967296) (b := 18446744073709551616) h5 (by decide)
  have h7 := sq_step (p := 3560841906445833920513) (k := 6) (a := 18446744073709551616) (b := 3069296506375449095284) h6 (by decide)
  have h8 := sq_step (p := 3560841906445833920513) (k := 7) (a := 3069296506375449095284) (b := 2357136660529220622262) h7 (by decide)
  have h9 := sq_step (p := 3560841906445833920513) (k := 8) (a := 2357136660529220622262) (b := 1355227689250626971162) h8 (by decide)
  have h10 := sq_step (p := 3560841906445833920513) (k := 9) (a := 1355227689250626971162) (b := 1569071231249504001526) h9 (by decide)
  have h11 := sq_step (p := 3560841906445833920513) (k := 10) (a := 1569071231249504001526) (b := 3560841906445833920512) h10 (by decide)
  simpa using h11

lemma dvd_F12_114689 : 114689 ∣ Nat.fermatNumber 12 := by
  apply dvd_fermat_of_neg_one (p := 114689) (k := 12) ?_ (by decide)
  have h0 : (2 : ZMod 114689) ^ (2 ^ 0) = ((2 : ℕ) : ZMod 114689) := by simp
  have h1 := sq_step (p := 114689) (k := 0) (a := 2) (b := 4) h0 (by decide)
  have h2 := sq_step (p := 114689) (k := 1) (a := 4) (b := 16) h1 (by decide)
  have h3 := sq_step (p := 114689) (k := 2) (a := 16) (b := 256) h2 (by decide)
  have h4 := sq_step (p := 114689) (k := 3) (a := 256) (b := 65536) h3 (by decide)
  have h5 := sq_step (p := 114689) (k := 4) (a := 65536) (b := 93624) h4 (by decide)
  have h6 := sq_step (p := 114689) (k := 5) (a := 93624) (b := 2484) h5 (by decide)
  have h7 := sq_step (p := 114689) (k := 6) (a := 2484) (b := 91739) h6 (by decide)
  have h8 := sq_step (p := 114689) (k := 7) (a := 91739) (b := 50612) h7 (by decide)
  have h9 := sq_step (p := 114689) (k := 8) (a := 50612) (b := 110418) h8 (by decide)
  have h10 := sq_step (p := 114689) (k := 9) (a := 110418) (b := 5890) h9 (by decide)
  have h11 := sq_step (p := 114689) (k := 10) (a := 5890) (b := 56022) h10 (by decide)
  have h12 := sq_step (p := 114689) (k := 11) (a := 56022) (b := 114688) h11 (by decide)
  simpa using h12

lemma dvd_F12_26017793 : 26017793 ∣ Nat.fermatNumber 12 := by
  apply dvd_fermat_of_neg_one (p := 26017793) (k := 12) ?_ (by decide)
  have h0 : (2 : ZMod 26017793) ^ (2 ^ 0) = ((2 : ℕ) : ZMod 26017793) := by simp
  have h1 := sq_step (p := 26017793) (k := 0) (a := 2) (b := 4) h0 (by decide)
  have h2 := sq_step (p := 26017793) (k := 1) (a := 4) (b := 16) h1 (by decide)
  have h3 := sq_step (p := 26017793) (k := 2) (a := 16) (b := 256) h2 (by decide)
  have h4 := sq_step (p := 26017793) (k := 3) (a := 256) (b := 65536) h3 (by decide)
  have h5 := sq_step (p := 26017793) (k := 4) (a := 65536) (b := 2031451) h4 (by decide)
  have h6 := sq_step (p := 26017793) (k := 5) (a := 2031451) (b := 6946499) h5 (by decide)
  have h7 := sq_step (p := 26017793) (k := 6) (a := 6946499) (b := 605137) h6 (by decide)
  have h8 := sq_step (p := 26017793) (k := 7) (a := 605137) (b := 16370087) h7 (by decide)
  have h9 := sq_step (p := 26017793) (k := 8) (a := 16370087) (b := 18907417) h8 (by decide)
  have h10 := sq_step (p := 26017793) (k := 9) (a := 18907417) (b := 9735085) h9 (by decide)
  have h11 := sq_step (p := 26017793) (k := 10) (a := 9735085) (b := 13549078) h10 (by decide)
  have h12 := sq_step (p := 26017793) (k := 11) (a := 13549078) (b := 26017792) h11 (by decide)
  simpa using h12

lemma dvd_F13_f1 : 2710954639361 ∣ Nat.fermatNumber 13 := by
  apply dvd_fermat_of_neg_one (p := 2710954639361) (k := 13) ?_ (by decide)
  have h0 : (2 : ZMod 2710954639361) ^ (2 ^ 0) = ((2 : ℕ) : ZMod 2710954639361) := by simp
  have h1 := sq_step (p := 2710954639361) (k := 0) (a := 2) (b := 4) h0 (by decide)
  have h2 := sq_step (p := 2710954639361) (k := 1) (a := 4) (b := 16) h1 (by decide)
  have h3 := sq_step (p := 2710954639361) (k := 2) (a := 16) (b := 256) h2 (by decide)
  have h4 := sq_step (p := 2710954639361) (k := 3) (a := 256) (b := 65536) h3 (by decide)
  have h5 := sq_step (p := 2710954639361) (k := 4) (a := 65536) (b := 4294967296) h4 (by decide)
  have h6 := sq_step (p := 2710954639361) (k := 5) (a := 4294967296) (b := 1722039479257) h5 (by decide)
  have h7 := sq_step (p := 2710954639361) (k := 6) (a := 1722039479257) (b := 116939979071) h6 (by decide)
  have h8 := sq_step (p := 2710954639361) (k := 7) (a := 116939979071) (b := 2648737067683) h7 (by decide)
  have h9 := sq_step (p := 2710954639361) (k := 8) (a := 2648737067683) (b := 1574622026290) h8 (by decide)
  have h10 := sq_step (p := 2710954639361) (k := 9) (a := 1574622026290) (b := 917487127022) h9 (by decide)
  have h11 := sq_step (p := 2710954639361) (k := 10) (a := 917487127022) (b := 1439319910768) h10 (by decide)
  have h12 := sq_step (p := 2710954639361) (k := 11) (a := 1439319910768) (b := 2080789819822) h11 (by decide)
  have h13 := sq_step (p := 2710954639361) (k := 12) (a := 2080789819822) (b := 2710954639360) h12 (by decide)
  simpa using h13

lemma dvd_F13_f2 : 2663848877152141313 ∣ Nat.fermatNumber 13 := by
  apply dvd_fermat_of_neg_one (p := 2663848877152141313) (k := 13) ?_ (by decide)
  have h0 : (2 : ZMod 2663848877152141313) ^ (2 ^ 0) = ((2 : ℕ) : ZMod 2663848877152141313) := by simp
  have h1 := sq_step (p := 2663848877152141313) (k := 0) (a := 2) (b := 4) h0 (by decide)
  have h2 := sq_step (p := 2663848877152141313) (k := 1) (a := 4) (b := 16) h1 (by decide)
  have h3 := sq_step (p := 2663848877152141313) (k := 2) (a := 16) (b := 256) h2 (by decide)
  have h4 := sq_step (p := 2663848877152141313) (k := 3) (a := 256) (b := 65536) h3 (by decide)
  have h5 := sq_step (p := 2663848877152141313) (k := 4) (a := 65536) (b := 4294967296) h4 (by decide)
  have h6 := sq_step (p := 2663848877152141313) (k := 5) (a := 4294967296) (b := 2463650810796703738) h5 (by decide)
  have h7 := sq_step (p := 2663848877152141313) (k := 6) (a := 2463650810796703738) (b := 1219222423055755081) h6 (by decide)
  have h8 := sq_step (p := 2663848877152141313) (k := 7) (a := 1219222423055755081) (b := 2646224227946674161) h7 (by decide)
  have h9 := sq_step (p := 2663848877152141313) (k := 8) (a := 2646224227946674161) (b := 1020437421519370238) h8 (by decide)
  have h10 := sq_step (p := 2663848877152141313) (k := 9) (a := 1020437421519370238) (b := 1645259443175892308) h9 (by decide)
  have h11 := sq_step (p := 2663848877152141313) (k := 10) (a := 1645259443175892308) (b := 1890768205728257391) h10 (by decide)
  have h12 := sq_step (p := 2663848877152141313) (k := 11) (a := 1890768205728257391) (b := 1007126374703831118) h11 (by decide)
  have h13 := sq_step (p := 2663848877152141313) (k := 12) (a := 1007126374703831118) (b := 2663848877152141312) h12 (by decide)
  simpa using h13

lemma dvd_F15_1214251009 : 1214251009 ∣ Nat.fermatNumber 15 := by
  apply dvd_fermat_of_neg_one (p := 1214251009) (k := 15) ?_ (by decide)
  have h0 : (2 : ZMod 1214251009) ^ (2 ^ 0) = ((2 : ℕ) : ZMod 1214251009) := by simp
  have h1 := sq_step (p := 1214251009) (k := 0) (a := 2) (b := 4) h0 (by decide)
  have h2 := sq_step (p := 1214251009) (k := 1) (a := 4) (b := 16) h1 (by decide)
  have h3 := sq_step (p := 1214251009) (k := 2) (a := 16) (b := 256) h2 (by decide)
  have h4 := sq_step (p := 1214251009) (k := 3) (a := 256) (b := 65536) h3 (by decide)
  have h5 := sq_step (p := 1214251009) (k := 4) (a := 65536) (b := 652214269) h4 (by decide)
  have h6 := sq_step (p := 1214251009) (k := 5) (a := 652214269) (b := 201225188) h5 (by decide)
  have h7 := sq_step (p := 1214251009) (k := 6) (a := 201225188) (b := 101305731) h6 (by decide)
  have h8 := sq_step (p := 1214251009) (k := 7) (a := 101305731) (b := 391125352) h7 (by decide)
  have h9 := sq_step (p := 1214251009) (k := 8) (a := 391125352) (b := 511906844) h8 (by decide)
  have h10 := sq_step (p := 1214251009) (k := 9) (a := 511906844) (b := 499081137) h9 (by decide)
  have h11 := sq_step (p := 1214251009) (k := 10) (a := 499081137) (b := 480822969) h10 (by decide)
  have h12 := sq_step (p := 1214251009) (k := 11) (a := 480822969) (b := 685339716) h11 (by decide)
  have h13 := sq_step (p := 1214251009) (k := 12) (a := 685339716) (b := 424107494) h12 (by decide)
  have h14 := sq_step (p := 1214251009) (k := 13) (a := 424107494) (b := 579903821) h13 (by decide)
  have h15 := sq_step (p := 1214251009) (k := 14) (a := 579903821) (b := 1214251008) h14 (by decide)
  simpa using h15

lemma dvd_F16_825753601 : 825753601 ∣ Nat.fermatNumber 16 := by
  apply dvd_fermat_of_neg_one (p := 825753601) (k := 16) ?_ (by decide)
  have h0 : (2 : ZMod 825753601) ^ (2 ^ 0) = ((2 : ℕ) : ZMod 825753601) := by simp
  have h1 := sq_step (p := 825753601) (k := 0) (a := 2) (b := 4) h0 (by decide)
  have h2 := sq_step (p := 825753601) (k := 1) (a := 4) (b := 16) h1 (by decide)
  have h3 := sq_step (p := 825753601) (k := 2) (a := 16) (b := 256) h2 (by decide)
  have h4 := sq_step (p := 825753601) (k := 3) (a := 256) (b := 65536) h3 (by decide)
  have h5 := sq_step (p := 825753601) (k := 4) (a := 65536) (b := 166199291) h4 (by decide)
  have h6 := sq_step (p := 825753601) (k := 5) (a := 166199291) (b := 719950978) h5 (by decide)
  have h7 := sq_step (p := 825753601) (k := 6) (a := 719950978) (b := 113806991) h6 (by decide)
  have h8 := sq_step (p := 825753601) (k := 7) (a := 113806991) (b := 90414577) h7 (by decide)
  have h9 := sq_step (p := 825753601) (k := 8) (a := 90414577) (b := 234909129) h8 (by decide)
  have h10 := sq_step (p := 825753601) (k := 9) (a := 234909129) (b := 726734450) h9 (by decide)
  have h11 := sq_step (p := 825753601) (k := 10) (a := 726734450) (b := 444887051) h10 (by decide)
  have h12 := sq_step (p := 825753601) (k := 11) (a := 444887051) (b := 582500677) h11 (by decide)
  have h13 := sq_step (p := 825753601) (k := 12) (a := 582500677) (b := 547762015) h12 (by decide)
  have h14 := sq_step (p := 825753601) (k := 13) (a := 547762015) (b := 218604178) h13 (by decide)
  have h15 := sq_step (p := 825753601) (k := 14) (a := 218604178) (b := 498470358) h14 (by decide)
  have h16 := sq_step (p := 825753601) (k := 15) (a := 498470358) (b := 825753600) h15 (by decide)
  simpa using h16

lemma dvd_F17_31065037602817 : 31065037602817 ∣ Nat.fermatNumber 17 := by
  apply dvd_fermat_of_neg_one (p := 31065037602817) (k := 17) ?_ (by decide)
  have h0 : (2 : ZMod 31065037602817) ^ (2 ^ 0) = ((2 : ℕ) : ZMod 31065037602817) := by simp
  have h1 := sq_step (p := 31065037602817) (k := 0) (a := 2) (b := 4) h0 (by decide)
  have h2 := sq_step (p := 31065037602817) (k := 1) (a := 4) (b := 16) h1 (by decide)
  have h3 := sq_step (p := 31065037602817) (k := 2) (a := 16) (b := 256) h2 (by decide)
  have h4 := sq_step (p := 31065037602817) (k := 3) (a := 256) (b := 65536) h3 (by decide)
  have h5 := sq_step (p := 31065037602817) (k := 4) (a := 65536) (b := 4294967296) h4 (by decide)
  have h6 := sq_step (p := 31065037602817) (k := 5) (a := 4294967296) (b := 14094780788846) h5 (by decide)
  have h7 := sq_step (p := 31065037602817) (k := 6) (a := 14094780788846) (b := 23863838007525) h6 (by decide)
  have h8 := sq_step (p := 31065037602817) (k := 7) (a := 23863838007525) (b := 2948439122828) h7 (by decide)
  have h9 := sq_step (p := 31065037602817) (k := 8) (a := 2948439122828) (b := 12495367303868) h8 (by decide)
  have h10 := sq_step (p := 31065037602817) (k := 9) (a := 12495367303868) (b := 146254547590) h9 (by decide)
  have h11 := sq_step (p := 31065037602817) (k := 10) (a := 146254547590) (b := 14756822583080) h10 (by decide)
  have h12 := sq_step (p := 31065037602817) (k := 11) (a := 14756822583080) (b := 10718684629945) h11 (by decide)
  have h13 := sq_step (p := 31065037602817) (k := 12) (a := 10718684629945) (b := 24345465612770) h12 (by decide)
  have h14 := sq_step (p := 31065037602817) (k := 13) (a := 24345465612770) (b := 28610940716071) h13 (by decide)
  have h15 := sq_step (p := 31065037602817) (k := 14) (a := 28610940716071) (b := 652724177539) h14 (by decide)
  have h16 := sq_step (p := 31065037602817) (k := 15) (a := 652724177539) (b := 12660474327985) h15 (by decide)
  have h17 := sq_step (p := 31065037602817) (k := 16) (a := 12660474327985) (b := 31065037602816) h16 (by decide)
  simpa using h17

lemma dvd_F18_13631489 : 13631489 ∣ Nat.fermatNumber 18 := by
  apply dvd_fermat_of_neg_one (p := 13631489) (k := 18) ?_ (by decide)
  have h0 : (2 : ZMod 13631489) ^ (2 ^ 0) = ((2 : ℕ) : ZMod 13631489) := by simp
  have h1 := sq_step (p := 13631489) (k := 0) (a := 2) (b := 4) h0 (by decide)
  have h2 := sq_step (p := 13631489) (k := 1) (a := 4) (b := 16) h1 (by decide)
  have h3 := sq_step (p := 13631489) (k := 2) (a := 16) (b := 256) h2 (by decide)
  have h4 := sq_step (p := 13631489) (k := 3) (a := 256) (b := 65536) h3 (by decide)
  have h5 := sq_step (p := 13631489) (k := 4) (a := 65536) (b := 1048261) h4 (by decide)
  have h6 := sq_step (p := 13631489) (k := 5) (a := 1048261) (b := 3164342) h5 (by decide)
  have h7 := sq_step (p := 13631489) (k := 6) (a := 3164342) (b := 9153547) h6 (by decide)
  have h8 := sq_step (p := 13631489) (k := 7) (a := 9153547) (b := 3341897) h7 (by decide)
  have h9 := sq_step (p := 13631489) (k := 8) (a := 3341897) (b := 10252398) h8 (by decide)
  have h10 := sq_step (p := 13631489) (k := 9) (a := 10252398) (b := 2803299) h9 (by decide)
  have h11 := sq_step (p := 13631489) (k := 10) (a := 2803299) (b := 32346) h10 (by decide)
  have h12 := sq_step (p := 13631489) (k := 11) (a := 32346) (b := 10270552) h11 (by decide)
  have h13 := sq_step (p := 13631489) (k := 12) (a := 10270552) (b := 580251) h12 (by decide)
  have h14 := sq_step (p := 13631489) (k := 13) (a := 580251) (b := 7076190) h13 (by decide)
  have h15 := sq_step (p := 13631489) (k := 14) (a := 7076190) (b := 11792823) h14 (by decide)
  have h16 := sq_step (p := 13631489) (k := 15) (a := 11792823) (b := 1598622) h15 (by decide)
  have h17 := sq_step (p := 13631489) (k := 16) (a := 1598622) (b := 1635631) h16 (by decide)
  have h18 := sq_step (p := 13631489) (k := 17) (a := 1635631) (b := 13631488) h17 (by decide)
  simpa using h18

lemma dvd_F18_f2 : 81274690703860512587777 ∣ Nat.fermatNumber 18 := by
  apply dvd_fermat_of_neg_one (p := 81274690703860512587777) (k := 18) ?_ (by decide)
  have h0 : (2 : ZMod 81274690703860512587777) ^ (2 ^ 0) = ((2 : ℕ) : ZMod 81274690703860512587777) := by simp
  have h1 := sq_step (p := 81274690703860512587777) (k := 0) (a := 2) (b := 4) h0 (by decide)
  have h2 := sq_step (p := 81274690703860512587777) (k := 1) (a := 4) (b := 16) h1 (by decide)
  have h3 := sq_step (p := 81274690703860512587777) (k := 2) (a := 16) (b := 256) h2 (by decide)
  have h4 := sq_step (p := 81274690703860512587777) (k := 3) (a := 256) (b := 65536) h3 (by decide)
  have h5 := sq_step (p := 81274690703860512587777) (k := 4) (a := 65536) (b := 4294967296) h4 (by decide)
  have h6 := sq_step (p := 81274690703860512587777) (k := 5) (a := 4294967296) (b := 18446744073709551616) h5 (by decide)
  have h7 := sq_step (p := 81274690703860512587777) (k := 6) (a := 18446744073709551616) (b := 25855605151777247597751) h6 (by decide)
  have h8 := sq_step (p := 81274690703860512587777) (k := 7) (a := 25855605151777247597751) (b := 29861937464182673973188) h7 (by decide)
  have h9 := sq_step (p := 81274690703860512587777) (k := 8) (a := 29861937464182673973188) (b := 54682363270937173604437) h8 (by decide)
  have h10 := sq_step (p := 81274690703860512587777) (k := 9) (a := 54682363270937173604437) (b := 72615204318521639508108) h9 (by decide)
  have h11 := sq_step (p := 81274690703860512587777) (k := 10) (a := 72615204318521639508108) (b := 28566458183629092520628) h10 (by decide)
  have h12 := sq_step (p := 81274690703860512587777) (k := 11) (a := 28566458183629092520628) (b := 6908221700960968684588) h11 (by decide)
  have h13 := sq_step (p := 81274690703860512587777) (k := 12) (a := 6908221700960968684588) (b := 73379524006391106697565) h12 (by decide)
  have h14 := sq_step (p := 81274690703860512587777) (k := 13) (a := 73379524006391106697565) (b := 8172464363536267207547) h13 (by decide)
  have h15 := sq_step (p := 81274690703860512587777) (k := 14) (a := 8172464363536267207547) (b := 66256524079696495488677) h14 (by decide)
  have h16 := sq_step (p := 81274690703860512587777) (k := 15) (a := 66256524079696495488677) (b := 80887735892844728548425) h15 (by decide)
  have h17 := sq_step (p := 81274690703860512587777) (k := 16) (a := 80887735892844728548425) (b := 66567317205068245190383) h16 (by decide)
  have h18 := sq_step (p := 81274690703860512587777) (k := 17) (a := 66567317205068245190383) (b := 81274690703860512587776) h17 (by decide)
  simpa using h18

lemma dvd_F19_70525124609 : 70525124609 ∣ Nat.fermatNumber 19 := by
  apply dvd_fermat_of_neg_one (p := 70525124609) (k := 19) ?_ (by decide)
  have h0 : (2 : ZMod 70525124609) ^ (2 ^ 0) = ((2 : ℕ) : ZMod 70525124609) := by simp
  have h1 := sq_step (p := 70525124609) (k := 0) (a := 2) (b := 4) h0 (by decide)
  have h2 := sq_step (p := 70525124609) (k := 1) (a := 4) (b := 16) h1 (by decide)
  have h3 := sq_step (p := 70525124609) (k := 2) (a := 16) (b := 256) h2 (by decide)
  have h4 := sq_step (p := 70525124609) (k := 3) (a := 256) (b := 65536) h3 (by decide)
  have h5 := sq_step (p := 70525124609) (k := 4) (a := 65536) (b := 4294967296) h4 (by decide)
  have h6 := sq_step (p := 70525124609) (k := 5) (a := 4294967296) (b := 17914453655) h5 (by decide)
  have h7 := sq_step (p := 70525124609) (k := 6) (a := 17914453655) (b := 53638755428) h6 (by decide)
  have h8 := sq_step (p := 70525124609) (k := 7) (a := 53638755428) (b := 9063827964) h7 (by decide)
  have h9 := sq_step (p := 70525124609) (k := 8) (a := 9063827964) (b := 52464261589) h8 (by decide)
  have h10 := sq_step (p := 70525124609) (k := 9) (a := 52464261589) (b := 22031873826) h9 (by decide)
  have h11 := sq_step (p := 70525124609) (k := 10) (a := 22031873826) (b := 60560501547) h10 (by decide)
  have h12 := sq_step (p := 70525124609) (k := 11) (a := 60560501547) (b := 62625610890) h11 (by decide)
  have h13 := sq_step (p := 70525124609) (k := 12) (a := 62625610890) (b := 63745862117) h12 (by decide)
  have h14 := sq_step (p := 70525124609) (k := 13) (a := 63745862117) (b := 53742094424) h13 (by decide)
  have h15 := sq_step (p := 70525124609) (k := 14) (a := 53742094424) (b := 42002089058) h14 (by decide)
  have h16 := sq_step (p := 70525124609) (k := 15) (a := 42002089058) (b := 45617700793) h15 (by decide)
  have h17 := sq_step (p := 70525124609) (k := 16) (a := 45617700793) (b := 15503258458) h16 (by decide)
  have h18 := sq_step (p := 70525124609) (k := 17) (a := 15503258458) (b := 58006288948) h17 (by decide)
  have h19 := sq_step (p := 70525124609) (k := 18) (a := 58006288948) (b := 70525124608) h18 (by decide)
  simpa using h19

lemma dvd_F19_f3 : 37590055514133754286524446080499713 ∣ Nat.fermatNumber 19 := by
  apply dvd_fermat_of_neg_one (p := 37590055514133754286524446080499713) (k := 19) ?_ (by decide)
  have h0 : (2 : ZMod 37590055514133754286524446080499713) ^ (2 ^ 0) = ((2 : ℕ) : ZMod 37590055514133754286524446080499713) := by simp
  have h1 := sq_step (p := 37590055514133754286524446080499713) (k := 0) (a := 2) (b := 4) h0 (by decide)
  have h2 := sq_step (p := 37590055514133754286524446080499713) (k := 1) (a := 4) (b := 16) h1 (by decide)
  have h3 := sq_step (p := 37590055514133754286524446080499713) (k := 2) (a := 16) (b := 256) h2 (by decide)
  have h4 := sq_step (p := 37590055514133754286524446080499713) (k := 3) (a := 256) (b := 65536) h3 (by decide)
  have h5 := sq_step (p := 37590055514133754286524446080499713) (k := 4) (a := 65536) (b := 4294967296) h4 (by decide)
  have h6 := sq_step (p := 37590055514133754286524446080499713) (k := 5) (a := 4294967296) (b := 18446744073709551616) h5 (by decide)
  have h7 := sq_step (p := 37590055514133754286524446080499713) (k := 6) (a := 18446744073709551616) (b := 17184406999719661755321511084809380) h6 (by decide)
  have h8 := sq_step (p := 37590055514133754286524446080499713) (k := 7) (a := 17184406999719661755321511084809380) (b := 33813868812760709496222565272778439) h7 (by decide)
  have h9 := sq_step (p := 37590055514133754286524446080499713) (k := 8) (a := 33813868812760709496222565272778439) (b := 2720424525854456000263575705033188) h8 (by decide)
  have h10 := sq_step (p := 37590055514133754286524446080499713) (k := 9) (a := 2720424525854456000263575705033188) (b := 35281900354631469724507162529124995) h9 (by decide)
  have h11 := sq_step (p := 37590055514133754286524446080499713) (k := 10) (a := 35281900354631469724507162529124995) (b := 7168422852765542804992854073801472) h10 (by decide)
  have h12 := sq_step (p := 37590055514133754286524446080499713) (k := 11) (a := 7168422852765542804992854073801472) (b := 1261318785571326256777487964852034) h11 (by decide)
  have h13 := sq_step (p := 37590055514133754286524446080499713) (k := 12) (a := 1261318785571326256777487964852034) (b := 2230333700614629722535985510663553) h12 (by decide)
  have h14 := sq_step (p := 37590055514133754286524446080499713) (k := 13) (a := 2230333700614629722535985510663553) (b := 10592642766246551293887240061561919) h13 (by decide)
  have h15 := sq_step (p := 37590055514133754286524446080499713) (k := 14) (a := 10592642766246551293887240061561919) (b := 17033430172537861606387587059918407) h14 (by decide)
  have h16 := sq_step (p := 37590055514133754286524446080499713) (k := 15) (a := 17033430172537861606387587059918407) (b := 5456307150096128012886335843745776) h15 (by decide)
  have h17 := sq_step (p := 37590055514133754286524446080499713) (k := 16) (a := 5456307150096128012886335843745776) (b := 24233620761838337248607024050852669) h16 (by decide)
  have h18 := sq_step (p := 37590055514133754286524446080499713) (k := 17) (a := 24233620761838337248607024050852669) (b := 1749356434540586322680518150010252) h17 (by decide)
  have h19 := sq_step (p := 37590055514133754286524446080499713) (k := 18) (a := 1749356434540586322680518150010252) (b := 37590055514133754286524446080499712) h18 (by decide)
  simpa using h19

/-- Any odd divisor of F_k divides n when v_2(n) = 2^k * t with t odd. -/
lemma fermat_dvd_n {n k t m : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (ht : Odd t) (ha : padicValNat 2 n = 2 ^ k * t)
    (hm_odd : m.Coprime 2) (hmF : m ∣ Nat.fermatNumber k) : m ∣ n := by
  have htpos : 0 < t := by
    obtain ⟨u, hu⟩ := ht
    omega
  have hapos : 0 < padicValNat 2 n := by
    rw [ha]
    exact Nat.mul_pos (by positivity) htpos
  have h2 : 2 ∣ n := dvd_of_one_le_padicValNat (by omega)
  have hmul : Nat.fermatNumber k ∣ 2 ^ padicValNat 2 n + 1 := by
    have h1 := ht.nat_add_dvd_pow_add_pow ((2 : ℕ) ^ 2 ^ k) 1
    rw [one_pow, ← pow_mul, ← ha] at h1
    exact h1
  exact component_divisor hn Nat.prime_two h2 hm_odd
    (by rw [Nat.factorization_def _ Nat.prime_two]; exact hmF.trans hmul)

/-- Every odd prime p != 5 dividing n with p % 3 = 2 must equal the unique repeated prime z. -/
lemma two_mod_three_eq_z {n z p : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (huniq : ∀ q, q.Prime → q ≠ 2 → q ≠ z → ¬ q ^ 2 ∣ n)
    (h5 : 5 ∣ n) (h3sq : ¬ 3 ^ 2 ∣ n) (h5sq : ¬ 5 ^ 2 ∣ n)
    (hp : p.Prime) (hp2 : p ≠ 2) (hp5 : p ≠ 5) (hp3 : p % 3 = 2) (hpn : p ∣ n) :
    p = z := by
  by_contra hpz
  have h1 : n.factorization p % 2 ≠ 1 :=
    no_second_source hn hp hpn hp5 (by decide) h5 h5sq (by decide : (3 ^ 2 : ℕ).Coprime 2)
      (by decide) h3sq (d := 1) (by simp; omega)
  have hsq : p ^ 2 ∣ n := power_divides hn hp hpn (lift_power_of_two (by decide) (one_dvd _) h1)
  exact huniq p hp hp2 hpz hsq

/-- Two coprime odd 2-mod-3 divisors of F_k (neither divisible by 5) force two distinct
repeated odd primes, contradicting S = {z}. -/
lemma coprime_two_mod_three_obstruction {n k t z a b : ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n)
    (huniq : ∀ q, q.Prime → q ≠ 2 → q ≠ z → ¬ q ^ 2 ∣ n)
    (h5 : 5 ∣ n) (h3sq : ¬ 3 ^ 2 ∣ n) (h5sq : ¬ 5 ^ 2 ∣ n)
    (ht : Odd t) (ha : padicValNat 2 n = 2 ^ k * t)
    (ha_odd : a.Coprime 2) (hb_odd : b.Coprime 2)
    (ha3 : a % 3 = 2) (hb3 : b % 3 = 2)
    (ha5 : ¬ 5 ∣ a) (hb5 : ¬ 5 ∣ b)
    (hcop : a.Coprime b)
    (haF : a ∣ Nat.fermatNumber k) (hbF : b ∣ Nat.fermatNumber k) : False := by
  obtain ⟨p, hpp, hpa, hp3⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1.exists_prime_mod3 a ha3
  obtain ⟨q, hqp, hqb, hq3⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1.exists_prime_mod3 b hb3
  have han : a ∣ n := fermat_dvd_n hn ht ha ha_odd haF
  have hbn : b ∣ n := fermat_dvd_n hn ht ha hb_odd hbF
  have hp2 : p ≠ 2 := by
    intro h
    subst h
    have : 2 ∣ Nat.gcd a 2 := Nat.dvd_gcd hpa (dvd_refl 2)
    rw [ha_odd.gcd_eq_one] at this
    exact (by decide : ¬ 2 ∣ 1) this
  have hq2 : q ≠ 2 := by
    intro h
    subst h
    have : 2 ∣ Nat.gcd b 2 := Nat.dvd_gcd hqb (dvd_refl 2)
    rw [hb_odd.gcd_eq_one] at this
    exact (by decide : ¬ 2 ∣ 1) this
  have hp5 : p ≠ 5 := fun h => ha5 (h ▸ hpa)
  have hq5 : q ≠ 5 := fun h => hb5 (h ▸ hqb)
  have hpz : p = z := two_mod_three_eq_z hn huniq h5 h3sq h5sq hpp hp2 hp5 hp3 (hpa.trans han)
  have hqz : q = z := two_mod_three_eq_z hn huniq h5 h3sq h5sq hqp hq2 hq5 hq3 (hqb.trans hbn)
  have hpq : p = q := hpz.trans hqz.symm
  subst hpq
  have hdvd : p ∣ Nat.gcd a b := Nat.dvd_gcd hpa hqb
  rw [hcop.gcd_eq_one] at hdvd
  exact hpp.ne_one (Nat.dvd_one.mp hdvd)

/-- A prime p | F_k with p % 3 = 1 whose successor p + 1 is divisible by a forbidden odd prime q
cannot be simple and cannot equal z (since z % 3 = 2). -/
lemma one_mod_three_forbidden_obstruction {n k t z p q : ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n)
    (huniq : ∀ r, r.Prime → r ≠ 2 → r ≠ z → ¬ r ^ 2 ∣ n)
    (hz3 : z % 3 = 2)
    (ht : Odd t) (ha : padicValNat 2 n = 2 ^ k * t)
    (hp : p.Prime) (hp2 : p ≠ 2) (hp_odd : p.Coprime 2) (hp3 : p % 3 = 1)
    (hpF : p ∣ Nat.fermatNumber k)
    (hq_odd : q.Coprime 2) (hqp : q ∣ p + 1) (hqn : ¬ q ∣ n) : False := by
  have hpn : p ∣ n := fermat_dvd_n hn ht ha hp_odd hpF
  have hpz : p ≠ z := by omega
  have hpsq : ¬ p ^ 2 ∣ n := huniq p hp hp2 hpz
  exact hqn (next_prime hn hp hpn hpsq hq_odd hqp)

/-- A prime p | F_k with p % 3 = 1, p != 19, and 5 | p + 1 forces p^2 | n (since 5 is already
supplied by 19 + 1), contradicting S = {z} with z % 3 = 2. -/
lemma one_mod_three_five_obstruction {n k t z p : ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n)
    (huniq : ∀ r, r.Prime → r ≠ 2 → r ≠ z → ¬ r ^ 2 ∣ n)
    (hz3 : z % 3 = 2) (h19 : 19 ∣ n) (h19sq : ¬ 19 ^ 2 ∣ n) (h5sq : ¬ 5 ^ 2 ∣ n)
    (ht : Odd t) (ha : padicValNat 2 n = 2 ^ k * t)
    (hp : p.Prime) (hp2 : p ≠ 2) (hp19 : p ≠ 19) (hp_odd : p.Coprime 2) (hp3 : p % 3 = 1)
    (hpF : p ∣ Nat.fermatNumber k) (h5p : 5 ∣ p + 1) : False := by
  have hpn : p ∣ n := fermat_dvd_n hn ht ha hp_odd hpF
  have hpz : p ≠ z := by omega
  have h1 : n.factorization p % 2 ≠ 1 :=
    no_second_five hn hp hpn hp19 h19 h19sq h5sq (d := 1) (by simpa using h5p)
  have hsq : p ^ 2 ∣ n := power_divides hn hp hpn (lift_power_of_two (by decide) (one_dvd _) h1)
  exact huniq p hp hp2 hpz hsq

/-- Exact six-prime residual Euler-product identity on the 607 branch. -/
lemma residual_euler_product {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (h3 : 3 ∣ n) (h5 : 5 ∣ n) (h7 : 7 ∣ n) (h19 : 19 ∣ n) (h31 : 31 ∣ n) (h607 : 607 ∣ n)
    (hsq : ∀ p ∈ ([3, 5, 7, 19, 31, 607] : List ℕ), ¬ p ^ 2 ∣ n) :
    (∏ p ∈ n.primeFactors \ {3, 5, 7, 19, 31, 607},
      (1 + 1 / ((p : ℚ) ^ n.factorization p))) = 131719 / 131072 := by
  obtain ⟨hpos, hprod_nat⟩ := sum_udiv_of_isUnitaryPerfect hn
  rw [sum_udiv_eq_prod hpos.ne'] at hprod_nat
  have hself_nat : ∏ p ∈ n.primeFactors, p ^ n.factorization p = n := by
    rw [← Nat.support_factorization]
    exact Nat.prod_factorization_pow_eq_self hpos.ne'
  have hfull : ∏ p ∈ n.primeFactors, (1 + 1 / ((p : ℚ) ^ n.factorization p)) = 2 := by
    have hterm : ∀ p ∈ n.primeFactors,
        (1 + 1 / ((p : ℚ) ^ n.factorization p)) =
          ((1 + p ^ n.factorization p : ℕ) : ℚ) / ((p ^ n.factorization p : ℕ) : ℚ) := by
      intro p hp
      have hp_pos : 0 < p := (Nat.prime_of_mem_primeFactors hp).pos
      have hpow_ne : ((p : ℚ) ^ n.factorization p) ≠ 0 := by positivity
      push_cast
      field_simp
      ring
    rw [Finset.prod_congr rfl hterm, Finset.prod_div_distrib]
    have hnum : (∏ p ∈ n.primeFactors, ((1 + p ^ n.factorization p : ℕ) : ℚ)) = (2 * n : ℚ) := by
      rw [← Nat.cast_prod, hprod_nat]
      push_cast
      rfl
    have hden : (∏ p ∈ n.primeFactors, ((p ^ n.factorization p : ℕ) : ℚ)) = (n : ℚ) := by
      rw [← Nat.cast_prod, hself_nat]
    rw [hnum, hden]
    have hn_ne : (n : ℚ) ≠ 0 := by exact_mod_cast hpos.ne'
    field_simp
  let F : Finset ℕ := {3, 5, 7, 19, 31, 607}
  have hFsub : F ⊆ n.primeFactors := by
    intro p hp
    simp only [F, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
    · exact Nat.mem_primeFactors.mpr ⟨by norm_num, h3, hpos.ne'⟩
    · exact Nat.mem_primeFactors.mpr ⟨by norm_num, h5, hpos.ne'⟩
    · exact Nat.mem_primeFactors.mpr ⟨by norm_num, h7, hpos.ne'⟩
    · exact Nat.mem_primeFactors.mpr ⟨by norm_num, h19, hpos.ne'⟩
    · exact Nat.mem_primeFactors.mpr ⟨by norm_num, h31, hpos.ne'⟩
    · exact Nat.mem_primeFactors.mpr ⟨by norm_num, h607, hpos.ne'⟩
  have hfac1 (p : ℕ) (hp : p.Prime) (hpn : p ∣ n) (hpsq : ¬ p ^ 2 ∣ n) :
      n.factorization p = 1 := by
    have hge := hp.factorization_pos_of_dvd hpos.ne' hpn
    have hlt := mt (hp.pow_dvd_iff_le_factorization hpos.ne').mpr hpsq
    omega
  have hf3 : n.factorization 3 = 1 := hfac1 3 (by norm_num) h3 (hsq 3 (by decide))
  have hf5 : n.factorization 5 = 1 := hfac1 5 (by norm_num) h5 (hsq 5 (by decide))
  have hf7 : n.factorization 7 = 1 := hfac1 7 (by norm_num) h7 (hsq 7 (by decide))
  have hf19 : n.factorization 19 = 1 := hfac1 19 (by norm_num) h19 (hsq 19 (by decide))
  have hf31 : n.factorization 31 = 1 := hfac1 31 (by norm_num) h31 (hsq 31 (by decide))
  have hf607 : n.factorization 607 = 1 := hfac1 607 (by norm_num) h607 (hsq 607 (by decide))
  have hFprod : ∏ p ∈ F, (1 + 1 / ((p : ℚ) ^ n.factorization p)) = 262144 / 131719 := by
    simp only [F, Finset.prod_insert, Finset.mem_insert, Finset.mem_singleton,
      Finset.prod_singleton, Nat.reduceEqDiff, or_self, not_false_eq_true,
      hf3, hf5, hf7, hf19, hf31, hf607]
    norm_num
  have hsplit := Finset.prod_sdiff (f := fun p : ℕ => (1 + 1 / ((p : ℚ) ^ n.factorization p))) hFsub
  rw [hfull, hFprod] at hsplit
  dsimp only [F] at hsplit
  linarith

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H3_R2.H2 := by
  intro hlarge h14 hge20
  refine ⟨0, fun n hn _ S hS hadm hlim _ h3 h5 h7 h19 hres _ _ h31 hgap h607 hcard h256 hferm => ?_⟩
  exfalso
  obtain ⟨k, t, z, hk8, ht, ha, hzS, hz3, hzF, hzmod⟩ := hferm
  have hN : ∀ w ∈ S, w.Prime ∧ 128 ≤ w ∧ S.card + 3 ≤ w :=
    fun w hw => ⟨((hS w).mp hw).1, hadm w hw⟩
  have hge2100 := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1.adm_ge_2100 hN hlim
  have hz_spec := (hS z).mp hzS
  have hzp : z.Prime := hz_spec.1
  have hz2 : z ≠ 2 := hz_spec.2.1
  have hzsq : z ^ 2 ∣ n := hz_spec.2.2
  have hzn : z ∣ n := (dvd_pow_self z (by decide : 2 ≠ 0)).trans hzsq
  have hz2100 : 2100 ≤ z := hge2100 z hzS
  have hzeven : Even (n.factorization z) :=
    (hres S (Finset.Subset.refl _) hN hlim).2 z hzS hz3
  have huniq : ∀ p, p.Prime → p ≠ 2 → p ≠ z → ¬ p ^ 2 ∣ n := by
    intro p hp hp2 hpz hpsq
    have hpS : p ∈ S := (hS p).mpr ⟨hp, hp2, hpsq⟩
    exact hpz (Finset.card_le_one_iff.mp hcard.le hpS hzS)
  have hsq6 : ∀ p ∈ ([3, 5, 7, 19, 31, 607] : List ℕ), ¬ p ^ 2 ∣ n := by
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals
      exact huniq _ (by norm_num) (by decide) ((lt_of_lt_of_le (by decide) hz2100).ne)
  have h3sq : ¬ 3 ^ 2 ∣ n := hsq6 3 (by decide)
  have h5sq : ¬ 5 ^ 2 ∣ n := hsq6 5 (by decide)
  have h19sq : ¬ 19 ^ 2 ∣ n := hsq6 19 (by decide)
  have hres_prod := residual_euler_product hn h3 h5 h7 h19 h31 h607 hsq6
  have hapos : padicValNat 2 n ≠ 0 := by
    rw [ha]
    refine mul_ne_zero (pow_ne_zero k (by decide)) ?_
    obtain ⟨u, hu⟩ := ht
    rw [hu]
    exact Nat.succ_ne_zero _
  by_cases hzbig : 400000000000 ≤ z
  · exact hlarge n z hn huniq hzp hzbig hzn hzsq hzeven h256 hapos h3 h5 h7 h19 h31 h607 hgap hres_prod
  have hzlt : z < 400000000000 := Nat.lt_of_not_ge hzbig
  have hsmall : ∀ q ∈ ([17, 67, 113] : List ℕ), ¬ q ∣ n := by
    intro q hq hqn
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    all_goals
      have h := hgap _ (by norm_num) hqn (by decide)
      norm_num at h
  by_cases hk20 : 20 ≤ k
  · exact hge20 n k t z hn huniq hzp hz2100 hzlt hz3 hzsq hzeven hk20 ht ha hzF hzmod
      h3 h5 h7 h19 h31 h607 hgap hres_prod
  have hk_le19 : k ≤ 19 := Nat.le_of_lt_succ (Nat.lt_of_not_ge hk20)
  interval_cases k
  · -- k = 8: 1238926361552897 | F_8 and is prime with % 3 = 2, forcing z = 1238926361552897 >= 4e11
    have h8n : 1238926361552897 ∣ n :=
      fermat_dvd_n hn ht ha (by decide) dvd_F8_1238926361552897
    have hz_eq : 1238926361552897 = z :=
      two_mod_three_eq_z hn huniq h5 h3sq h5sq prime_1238926361552897
        (by decide) (by decide) (by decide) h8n
    rw [← hz_eq] at hzlt
    exact (by decide : ¬ 1238926361552897 < 400000000000) hzlt
  · -- k = 9
    exact coprime_two_mod_three_obstruction hn huniq h5 h3sq h5sq ht ha
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) dvd_F9_2424833 dvd_F9_f2
  · -- k = 10
    exact one_mod_three_five_obstruction hn huniq hz3 h19 h19sq h5sq ht ha
      prime_6487031809 (by decide) (by decide) (by decide) (by decide)
      dvd_F10_6487031809 (by decide)
  · -- k = 11
    exact coprime_two_mod_three_obstruction hn huniq h5 h3sq h5sq ht ha
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) dvd_F11_974849 dvd_F11_f4
  · -- k = 12
    exact coprime_two_mod_three_obstruction hn huniq h5 h3sq h5sq ht ha
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) dvd_F12_114689 dvd_F12_26017793
  · -- k = 13
    exact coprime_two_mod_three_obstruction hn huniq h5 h3sq h5sq ht ha
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) dvd_F13_f1 dvd_F13_f2
  · -- k = 14
    exact h14 n t z hn huniq hzp hz2100 hzlt hz3 hzsq ht ha hzF hzmod h3 h5 h7 h19 h31 h607 hgap
  · -- k = 15
    exact one_mod_three_forbidden_obstruction hn huniq hz3 ht ha
      prime_1214251009 (by decide) (by decide) (by decide)
      dvd_F15_1214251009 (by decide) (by decide) (hsmall 17 (by decide))
  · -- k = 16
    exact one_mod_three_forbidden_obstruction hn huniq hz3 ht ha
      prime_825753601 (by decide) (by decide) (by decide)
      dvd_F16_825753601 (by decide) (by decide) (hsmall 113 (by decide))
  · -- k = 17
    exact one_mod_three_forbidden_obstruction hn huniq hz3 ht ha
      prime_31065037602817 (by decide) (by decide) (by decide)
      dvd_F17_31065037602817 (by decide) (by decide) (hsmall 67 (by decide))
  · -- k = 18
    exact coprime_two_mod_three_obstruction hn huniq h5 h3sq h5sq ht ha
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) dvd_F18_13631489 dvd_F18_f2
  · -- k = 19
    exact coprime_two_mod_three_obstruction hn huniq h5 h3sq h5sq ht ha
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) dvd_F19_70525124609 dvd_F19_f3

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H3_R2_H2_R1
