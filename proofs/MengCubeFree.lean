import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Push
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Tauto

/-!
# Meng's multiplier bound by dimension and the four-dimensional cube-free bound

In "On Cube-Free Problems" (Electronic Journal of Combinatorics 33(1), 2026, #P1.16;
arXiv:2311.12318), Yuchen Meng studied projective d-cube-free subsets of Z_N (where d | N),
conjecturing that every d-cube-free subset A of Z_N satisfies |A| <= (d - 1) N / d (Conjecture 4).
To attack Conjecture 4, Meng proposed Conjecture 10: every {x, 2x, ..., (d - 1)x}-free subset A
of Z_N (with d | N) satisfies |A| <= (d - 1) N / d.

This file tests the multiplier condition at all x, including zero. For Meng's nonzero-x
family in §4.1, see MengCubeFreeSupplement.lean. The principal statements here are:
1. For d = 4 and EVERY positive integer N (not even requiring 4 | N), every {x, 2x, 3x}-free
   subset A of ZMod N satisfies 4 * |A| <= 3 * N.
2. Consequently, for EVERY positive integer N, every 4-cube-free subset A of ZMod N satisfies
   4 * |A| <= 3 * N (settling Meng's Conjecture 4 for d = 4).
3. For EVERY integer d >= 5, Meng's Conjecture 10 is FALSE: there exists N > 0 with d | N and
   a {x, 2x, ..., (d - 1)x}-free subset A of ZMod N with d * |A| > (d - 1) * N.
   Pulling back along ZMod (t * N) -> ZMod N yields infinitely many such N with a strictly
   positive density excess over (d - 1) / d.
4. At (d, N) = (5, 40), the explicit subset A = ZMod 40 \ {0, 4, 12, 20, 24, 28, 36} of size 33
   gives a counterexample (33 > 32 = 4 * 40 / 5). The minimum modulus is checked separately.

The witness at (5,40), its separating cube, and its lifts to multiples of 40 appeared in
@hypnopump's July 26, 2026 refutation:
https://gist.github.com/hypnopump/8a369af584796b25c9af586b4fe39385/664769b92bcfa2007c4c88d559ca94d5b6f20559
The all-dimension constructions use finite cyclic versions of the valuation classes in
J. Chapman, Lemma 3.3, https://doi.org/10.4064/aa190421-11-3.

Co-authors and owners of this primary proof: Cole Dexter and Gemini 4 Neon.
-/

namespace MengCubeFree

open scoped BigOperators

/-! ## Projective cubes and the all-generator multiplier condition -/

/-- A subset `A ⊆ ZMod N` is `{x, 2x, ..., (d-1)x}`-free if no `x ∈ ZMod N` has
all of `1*x, 2*x, ..., (d-1)*x` in `A`. -/
def IsMultipleFree {N : ℕ} (d : ℕ) (A : Finset (ZMod N)) : Prop :=
  ∀ x : ZMod N, ∃ k : ℕ, 1 ≤ k ∧ k < d ∧ ((k : ZMod N) * x) ∉ A

/-- A subset `A ⊆ ZMod N` is `d`-cube-free (Meng Definitions 1 and 2) if no multiset
of size `d` (represented as `a : Fin d → ZMod N`) has all its nonempty subset sums in `A`. -/
def IsCubeFree {N : ℕ} (d : ℕ) (A : Finset (ZMod N)) : Prop :=
  ∀ a : Fin d → ZMod N, ∃ I : Finset (Fin d), I.Nonempty ∧ (∑ i ∈ I, a i) ∉ A

/-! ## Basic counting lemmas in `ZMod N` -/

lemma card_filter_dvd_val {N m : ℕ} [NeZero N] (hm0 : 0 < m) (hmN : m ∣ N) :
    (Finset.univ.filter (fun x : ZMod N => m ∣ x.val)).card = N / m := by
  have hmul : m * (N / m) = N := Nat.mul_div_cancel' hmN
  refine Finset.card_eq_of_bijective
    (fun k _ => ((m * k : ℕ) : ZMod N))
    (fun x hx => ?_)
    (fun k hk => ?_)
    (fun k1 k2 hk1 hk2 h => ?_)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
    rcases hx with ⟨k, hk⟩
    have hklt : k < N / m := by
      have h1 : m * k < m * (N / m) := by rw [← hk, hmul]; exact x.val_lt
      exact (Nat.mul_lt_mul_left hm0).mp h1
    refine ⟨k, hklt, ?_⟩
    rw [← hk, ZMod.natCast_zmod_val]
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have hlt : m * k < N := by
      rw [← hmul]
      exact (Nat.mul_lt_mul_left hm0).mpr hk
    rw [ZMod.val_natCast_of_lt hlt]
    exact dvd_mul_right m k
  · have hlt1 : m * k1 < N := by rw [← hmul]; exact (Nat.mul_lt_mul_left hm0).mpr hk1
    have hlt2 : m * k2 < N := by rw [← hmul]; exact (Nat.mul_lt_mul_left hm0).mpr hk2
    have hval := congrArg ZMod.val h
    rw [ZMod.val_natCast_of_lt hlt1, ZMod.val_natCast_of_lt hlt2] at hval
    exact Nat.mul_left_cancel hm0 hval

lemma card_filter_mul_eq_le {N c : ℕ} [NeZero N] (hc : 0 < c) (y : ZMod N) :
    (Finset.univ.filter (fun x : ZMod N => (c : ZMod N) * x = y)).card ≤ c := by
  by_cases hne : (Finset.univ.filter (fun x : ZMod N => (c : ZMod N) * x = y)).Nonempty
  · rcases hne with ⟨x0, hx0⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx0
    have hinj : ∀ x1 ∈ Finset.univ.filter (fun x : ZMod N => (c : ZMod N) * x = y),
        ∀ x2 ∈ Finset.univ.filter (fun x : ZMod N => (c : ZMod N) * x = y),
        c * (x1 - x0).val / N = c * (x2 - x0).val / N → x1 = x2 := by
      intro x1 hx1 x2 hx2 hdiv
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx1 hx2
      have h1 : N ∣ c * (x1 - x0).val := by
        have hzero : ((c * (x1 - x0).val : ℕ) : ZMod N) = 0 := by
          push_cast; rw [ZMod.natCast_zmod_val, mul_sub, hx1, hx0, sub_self]
        exact (ZMod.natCast_eq_zero_iff _ _).mp hzero
      have h2 : N ∣ c * (x2 - x0).val := by
        have hzero : ((c * (x2 - x0).val : ℕ) : ZMod N) = 0 := by
          push_cast; rw [ZMod.natCast_zmod_val, mul_sub, hx2, hx0, sub_self]
        exact (ZMod.natCast_eq_zero_iff _ _).mp hzero
      have heq : c * (x1 - x0).val = c * (x2 - x0).val := by
        rw [← Nat.mul_div_cancel' h1, ← Nat.mul_div_cancel' h2, hdiv]
      have hval : (x1 - x0).val = (x2 - x0).val := Nat.mul_left_cancel hc heq
      have hsub : x1 - x0 = x2 - x0 := ZMod.val_injective N hval
      exact sub_left_inj.mp hsub
    have hmap : ∀ x ∈ Finset.univ.filter (fun x : ZMod N => (c : ZMod N) * x = y),
        c * (x - x0).val / N ∈ Finset.range c := by
      intro x _
      rw [Finset.mem_range]
      exact Nat.div_lt_of_lt_mul (by
        rw [mul_comm N c]
        exact (Nat.mul_lt_mul_left hc).mpr (x - x0).val_lt)
    calc (Finset.univ.filter (fun x : ZMod N => (c : ZMod N) * x = y)).card
        ≤ (Finset.range c).card := Finset.card_le_card_of_injOn _ hmap hinj
      _ = c := Finset.card_range c
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    rw [hne, Finset.card_empty]
    exact Nat.zero_le c

/-! ## Part 1: Complete Affirmative Resolution for `d = 4` (Conjectures 10 & 4) -/

/-- Truncated 3-adic valuation capped at `b`. -/
def val3 : ℕ → ℕ → ℕ
  | 0, _ => 0
  | b + 1, n => if 3 ∣ n then 1 + val3 b (n / 3) else 0

lemma val3_le (b n : ℕ) : val3 b n ≤ b := by
  induction b generalizing n with
  | zero => simp [val3]
  | succ b ih =>
    simp only [val3]
    split_ifs
    · have := ih (n / 3); omega
    · omega

lemma le_val3_iff (b k n : ℕ) (hk : k ≤ b) : k ≤ val3 b n ↔ 3 ^ k ∣ n := by
  induction k generalizing b n with
  | zero => simp
  | succ k ih =>
    cases b with
    | zero => omega
    | succ b =>
      simp only [val3]
      split_ifs with h3
      · constructor
        · intro h
          have h1 : k ≤ val3 b (n / 3) := by omega
          have hdvd : 3 ^ k ∣ n / 3 := (ih b (n / 3) (by omega)).mp h1
          rcases hdvd with ⟨q, hq⟩
          refine ⟨q, ?_⟩
          have hmul : 3 * (n / 3) = n := Nat.mul_div_cancel' h3
          rw [pow_succ', mul_assoc, ← hq, hmul]
        · intro h
          have hdvd : 3 ^ k ∣ n / 3 := by
            rcases h with ⟨q, hq⟩
            refine ⟨q, ?_⟩
            have hmul : 3 * (n / 3) = n := Nat.mul_div_cancel' h3
            rw [pow_succ', mul_assoc] at hq
            have : 3 * (n / 3) = 3 * (3 ^ k * q) := by rw [hmul, hq]
            exact Nat.mul_left_cancel (by decide : 0 < 3) this
          have h1 : k ≤ val3 b (n / 3) := (ih b (n / 3) (by omega)).mpr hdvd
          omega
      · constructor
        · intro h; omega
        · intro h
          exfalso
          apply h3
          exact dvd_trans (dvd_pow_self 3 (Nat.succ_ne_zero k)) h

lemma val3_eq_iff (b n : ℕ) : val3 b n = b ↔ 3 ^ b ∣ n := by
  constructor
  · intro h; exact (le_val3_iff b b n le_rfl).mp (by omega)
  · intro h
    have h1 := val3_le b n
    have h2 := (le_val3_iff b b n le_rfl).mpr h
    omega

lemma val3_eq_of_dvd_iff {b n m : ℕ} (h : ∀ k ≤ b, 3 ^ k ∣ n ↔ 3 ^ k ∣ m) :
    val3 b n = val3 b m := by
  apply le_antisymm
  · exact (le_val3_iff b (val3 b n) m (val3_le b n)).mpr
      ((h _ (val3_le b n)).mp ((le_val3_iff b (val3 b n) n (val3_le b n)).mp le_rfl))
  · exact (le_val3_iff b (val3 b m) n (val3_le b m)).mpr
      ((h _ (val3_le b m)).mpr ((le_val3_iff b (val3 b m) m (val3_le b m)).mp le_rfl))

lemma val3_mod (b N n : ℕ) (hN : 3 ^ b ∣ N) : val3 b (n % N) = val3 b n := by
  apply val3_eq_of_dvd_iff
  intro k hk
  have hkN : 3 ^ k ∣ N := dvd_trans (Nat.pow_dvd_pow 3 hk) hN
  exact Nat.dvd_mod_iff hkN

lemma val3_two_mul (b n : ℕ) : val3 b (2 * n) = val3 b n := by
  apply val3_eq_of_dvd_iff
  intro k _
  have hcop : Nat.Coprime (3 ^ k) 2 := Nat.Coprime.pow_left k (by decide : Nat.Coprime 3 2)
  exact hcop.dvd_mul_left

lemma val3_three_mul (b n : ℕ) : val3 b (3 * n) = min b (val3 b n + 1) := by
  cases b with
  | zero => simp [val3]
  | succ b =>
    have hlhs : val3 (b + 1) (3 * n) = 1 + val3 b n := by
      simp [val3]
    rw [hlhs]
    by_cases h : val3 (b + 1) n = b + 1
    · rw [h]
      have hdvd : 3 ^ (b + 1) ∣ n := (val3_eq_iff (b + 1) n).mp h
      have hdvd' : 3 ^ b ∣ n := dvd_trans (Nat.pow_dvd_pow 3 (Nat.le_succ b)) hdvd
      have hvb : val3 b n = b := (val3_eq_iff b n).mpr hdvd'
      omega
    · have hlt : val3 (b + 1) n ≤ b := by have := val3_le (b + 1) n; omega
      have hvb : val3 b n = val3 (b + 1) n := by
        apply le_antisymm
        · exact (le_val3_iff (b + 1) (val3 b n) n (by have := val3_le b n; omega)).mpr
            ((le_val3_iff b (val3 b n) n (val3_le b n)).mp le_rfl)
        · exact (le_val3_iff b (val3 (b + 1) n) n hlt).mpr
            ((le_val3_iff (b + 1) (val3 (b + 1) n) n (val3_le (b + 1) n)).mp le_rfl)
      omega

/-- Integer 3-adic weight function on `ℕ`, taking values in `{0, 1, 3, 4}`. -/
def weight3 (b n : ℕ) : ℕ :=
  let v := val3 b n
  if v < b then if v % 2 = 0 then 4 else 0
  else if b % 2 = 1 then 1 else 3

lemma weight3_le_four (b n : ℕ) : weight3 b n ≤ 4 := by
  unfold weight3
  dsimp only
  split_ifs <;> omega

lemma weight3_zero (n : ℕ) : weight3 0 n = 3 := by
  simp [weight3, val3]

lemma weight3_one (n : ℕ) : weight3 1 n = if 3 ∣ n then 1 else 4 := by
  unfold weight3
  dsimp only
  simp only [val3]
  split_ifs <;> omega

lemma weight3_add_two (b n : ℕ) :
    weight3 (b + 2) n =
      if ¬ 3 ∣ n then 4
      else if ¬ 9 ∣ n then 0
      else weight3 b (n / 9) := by
  unfold weight3
  dsimp only
  have h1 : val3 (b + 2) n = if 3 ∣ n then 1 + val3 (b + 1) (n / 3) else 0 := rfl
  rw [h1]
  by_cases h3 : 3 ∣ n
  · simp only [h3, not_true_eq_false, ↓reduceIte]
    have h2 : val3 (b + 1) (n / 3) = if 3 ∣ (n / 3) then 1 + val3 b ((n / 3) / 3) else 0 := rfl
    rw [h2]
    have h9iff : 9 ∣ n ↔ 3 ∣ (n / 3) := by
      constructor
      · rintro ⟨q, rfl⟩
        exact ⟨q, by omega⟩
      · rintro ⟨q, hq⟩
        refine ⟨q, ?_⟩
        have hmul : 3 * (n / 3) = n := Nat.mul_div_cancel' h3
        omega
    by_cases h9 : 9 ∣ n
    · have h3' : 3 ∣ (n / 3) := h9iff.mp h9
      simp only [h9, not_true_eq_false, ↓reduceIte, h3']
      have hdiv : n / 3 / 3 = n / 9 := Nat.div_div_eq_div_mul n 3 3
      rw [hdiv]
      split_ifs <;> omega
    · have h3' : ¬ 3 ∣ (n / 3) := fun h => h9 (h9iff.mpr h)
      simp only [h9, not_false_eq_true, ↓reduceIte, h3']
      split_ifs <;> omega
  · simp only [h3, not_false_eq_true, ↓reduceIte]
    split_ifs <;> omega

lemma sum_weight3_eq_three_mul (b : ℕ) :
    ∀ {N : ℕ} [NeZero N], 3 ^ b ∣ N →
      (∑ x : ZMod N, weight3 b x.val) = 3 * N := by
  induction b using Nat.strong_induction_on with
  | _ b ih =>
    intro N _ hN
    match b with
    | 0 =>
      simp [weight3_zero, ZMod.card, mul_comm]
    | 1 =>
      have h3N : 3 ∣ N := by simpa using hN
      have hsplit : (∑ x : ZMod N, weight3 1 x.val) =
          (∑ x ∈ Finset.univ.filter (fun x : ZMod N => 3 ∣ x.val), 1) +
          (∑ x ∈ Finset.univ.filter (fun x : ZMod N => ¬ 3 ∣ x.val), 4) := by
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun x : ZMod N => 3 ∣ x.val)]
        congr 1
        · refine Finset.sum_congr rfl (fun x hx => ?_)
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
          simp [weight3_one, hx]
        · refine Finset.sum_congr rfl (fun x hx => ?_)
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
          simp [weight3_one, hx]
      rw [hsplit]
      simp only [Finset.sum_const, smul_eq_mul, mul_one]
      have hc1 : (Finset.univ.filter (fun x : ZMod N => 3 ∣ x.val)).card = N / 3 :=
        card_filter_dvd_val (by decide) h3N
      have hc2 : (Finset.univ.filter (fun x : ZMod N => 3 ∣ x.val)).card +
          (Finset.univ.filter (fun x : ZMod N => ¬ 3 ∣ x.val)).card = N := by
        rw [Finset.card_filter_add_card_filter_not, Finset.card_univ, ZMod.card]
      have hdiv : 3 * (N / 3) = N := Nat.mul_div_cancel' h3N
      omega
    | b + 2 =>
      have h9N : 9 ∣ N := dvd_trans (by decide : 9 ∣ 3 ^ 2)
        (dvd_trans (Nat.pow_dvd_pow 3 (by omega : 2 ≤ b + 2)) hN)
      have h3N : 3 ∣ N := dvd_trans (by decide : 3 ∣ 9) h9N
      have hN9pos : 0 < N / 9 := Nat.div_pos (Nat.le_of_dvd (NeZero.pos N) h9N) (by decide)
      have : NeZero (N / 9) := ⟨hN9pos.ne'⟩
      have h3bN9 : 3 ^ b ∣ N / 9 := by
        rcases hN with ⟨q, hq⟩
        refine ⟨q, ?_⟩
        have : N = 9 * (3 ^ b * q) := by rw [hq, pow_add]; ring
        rw [this, Nat.mul_div_cancel_left _ (by decide : 0 < 9)]
      have hsum : (∑ x : ZMod N, weight3 (b + 2) x.val) =
          (∑ x ∈ Finset.univ.filter (fun x : ZMod N => ¬ 3 ∣ x.val), 4) +
          (∑ x ∈ Finset.univ.filter (fun x : ZMod N => 9 ∣ x.val), weight3 b (x.val / 9)) := by
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun x : ZMod N => 3 ∣ x.val)]
        rw [add_comm]
        congr 1
        · refine Finset.sum_congr rfl (fun x hx => ?_)
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
          simp [weight3_add_two, hx]
        · rw [← Finset.sum_filter_add_sum_filter_not
            (Finset.univ.filter (fun x : ZMod N => 3 ∣ x.val)) (fun x : ZMod N => 9 ∣ x.val)]
          have hzero : (∑ x ∈ (Finset.univ.filter (fun x : ZMod N => 3 ∣ x.val)).filter
              (fun x : ZMod N => ¬ 9 ∣ x.val), weight3 (b + 2) x.val) = 0 := by
            refine Finset.sum_eq_zero (fun x hx => ?_)
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
            simp [weight3_add_two, hx.1, hx.2]
          rw [hzero, add_zero]
          have hfilt : (Finset.univ.filter (fun x : ZMod N => 3 ∣ x.val)).filter
              (fun x : ZMod N => 9 ∣ x.val) =
              Finset.univ.filter (fun x : ZMod N => 9 ∣ x.val) := by
            ext x
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_iff_right_iff_imp]
            exact fun h => dvd_trans (by decide : 3 ∣ 9) h
          rw [hfilt]
          refine Finset.sum_congr rfl (fun x hx => ?_)
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
          have hx3 : 3 ∣ x.val := dvd_trans (by decide : 3 ∣ 9) hx
          simp [weight3_add_two, hx, hx3]
      have hbij : (∑ x ∈ Finset.univ.filter (fun x : ZMod N => 9 ∣ x.val), weight3 b (x.val / 9)) =
          ∑ y : ZMod (N / 9), weight3 b y.val := by
        symm
        refine Finset.sum_nbij (fun y : ZMod (N / 9) => ((9 * y.val : ℕ) : ZMod N))
          (fun y _ => ?_)
          (fun y1 _ y2 _ h => ?_)
          (fun x hx => ?_)
          (fun y _ => ?_)
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          have hlt : 9 * y.val < N := by
            have := Nat.mul_div_cancel' h9N
            have hy := y.val_lt
            omega
          rw [ZMod.val_natCast_of_lt hlt]
          exact dvd_mul_right 9 y.val
        · have hlt1 : 9 * y1.val < N := by
            have := Nat.mul_div_cancel' h9N; have := y1.val_lt; omega
          have hlt2 : 9 * y2.val < N := by
            have := Nat.mul_div_cancel' h9N; have := y2.val_lt; omega
          have hval := congrArg ZMod.val h
          rw [ZMod.val_natCast_of_lt hlt1, ZMod.val_natCast_of_lt hlt2] at hval
          exact ZMod.val_injective (N / 9) (by omega)
        · simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hx
          refine ⟨((x.val / 9 : ℕ) : ZMod (N / 9)), Finset.mem_univ _, ?_⟩
          have hlt : x.val / 9 < N / 9 := by
            have := Nat.mul_div_cancel' h9N
            have hxlt := x.val_lt
            omega
          dsimp only
          rw [ZMod.val_natCast_of_lt hlt, Nat.mul_div_cancel' hx, ZMod.natCast_zmod_val]
        · have hlt : 9 * y.val < N := by
            have := Nat.mul_div_cancel' h9N; have := y.val_lt; omega
          rw [ZMod.val_natCast_of_lt hlt, Nat.mul_div_cancel_left _ (by decide : 0 < 9)]
      rw [hsum, hbij, ih b (by omega) h3bN9]
      simp only [Finset.sum_const, smul_eq_mul]
      have hc1 : (Finset.univ.filter (fun x : ZMod N => 3 ∣ x.val)).card = N / 3 :=
        card_filter_dvd_val (by decide) h3N
      have hc2 : (Finset.univ.filter (fun x : ZMod N => 3 ∣ x.val)).card +
          (Finset.univ.filter (fun x : ZMod N => ¬ 3 ∣ x.val)).card = N := by
        rw [Finset.card_filter_add_card_filter_not, Finset.card_univ, ZMod.card]
      have hdiv3 : 3 * (N / 3) = N := Nat.mul_div_cancel' h3N
      have hdiv9 : 9 * (N / 9) = N := Nat.mul_div_cancel' h9N
      omega

lemma sum_weight3_two_mul_le {N b : ℕ} [NeZero N] (hN : 3 ^ b ∣ N) (y : ZMod N) :
    (∑ x ∈ Finset.univ.filter (fun x : ZMod N => (2 : ZMod N) * x = y), weight3 b x.val) ≤
      2 * weight3 b y.val := by
  have hconst : ∀ x ∈ Finset.univ.filter (fun x : ZMod N => (2 : ZMod N) * x = y),
      weight3 b x.val = weight3 b y.val := by
    intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
    have hval : (2 * x.val) % N = y.val := by
      have hcast : ((2 * x.val : ℕ) : ZMod N) = y := by
        push_cast; rw [ZMod.natCast_zmod_val]; exact hx
      rw [← hcast, ZMod.val_natCast]
    have hv : val3 b x.val = val3 b y.val := by
      rw [← hval, val3_mod b N (2 * x.val) hN, val3_two_mul]
    simp only [weight3, hv]
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul]
  have hcard : (Finset.univ.filter (fun x : ZMod N => (2 : ZMod N) * x = y)).card ≤ 2 := by
    simpa using card_filter_mul_eq_le (N := N) (c := 2) (by decide) y
  exact Nat.mul_le_mul_right _ hcard

lemma weight3_hit_bound {N b : ℕ} [NeZero N]
    (hN : 3 ^ b ∣ N) (hNmax : ¬ 3 ^ (b + 1) ∣ N) (y : ZMod N) :
    weight3 b y.val +
      (∑ x ∈ Finset.univ.filter (fun x : ZMod N => (2 : ZMod N) * x = y), weight3 b x.val) +
      (∑ x ∈ Finset.univ.filter (fun x : ZMod N => (3 : ZMod N) * x = y), weight3 b x.val) ≤ 12 := by
  have h2 := sum_weight3_two_mul_le hN y
  let S := Finset.univ.filter (fun x : ZMod N => (3 : ZMod N) * x = y)
  suffices h3 : 3 * weight3 b y.val + (∑ x ∈ S, weight3 b x.val) ≤ 12 by
    change weight3 b y.val + _ + (∑ x ∈ S, weight3 b x.val) ≤ 12
    omega
  have hScard : S.card ≤ 3 := by
    simpa [S] using card_filter_mul_eq_le (N := N) (c := 3) (by decide) y
  have hval3_eq : ∀ x : ZMod N, (3 : ZMod N) * x = y → min b (val3 b x.val + 1) = val3 b y.val := by
    intro x hx
    have hmod : (3 * x.val) % N = y.val := by
      have hcast : ((3 * x.val : ℕ) : ZMod N) = y := by
        push_cast; rw [ZMod.natCast_zmod_val]; exact hx
      rw [← hcast, ZMod.val_natCast]
    rw [← hmod, val3_mod b N (3 * x.val) hN, val3_three_mul]
  by_cases hlt : val3 b y.val < b
  · by_cases hev : val3 b y.val % 2 = 0
    · -- Case 1: val3 b y.val < b and even -> weight3 b y.val = 4, and every preimage has weight 0
      have hwy : weight3 b y.val = 4 := by simp [weight3, hlt, hev]
      have hzero : (∑ x ∈ S, weight3 b x.val) = 0 := by
        refine Finset.sum_eq_zero (fun x hx => ?_)
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hx
        have hv := hval3_eq x hx
        have hlt_x : val3 b x.val < b := by omega
        have hodd_x : val3 b x.val % 2 ≠ 0 := by omega
        simp [weight3, hlt_x, hodd_x]
      omega
    · -- Case 2: val3 b y.val < b and odd -> weight3 b y.val = 0, at most 3 preimages each ≤ 4
      have hwy : weight3 b y.val = 0 := by simp [weight3, hlt, hev]
      have hsum4 : (∑ x ∈ S, weight3 b x.val) ≤ S.card * 4 := by
        calc (∑ x ∈ S, weight3 b x.val) ≤ ∑ _x ∈ S, 4 :=
              Finset.sum_le_sum (fun x _ => weight3_le_four b x.val)
          _ = _ := by simp [Finset.sum_const]
      omega
  · -- val3 b y.val = b
    have hvy : val3 b y.val = b := by have := val3_le b y.val; omega
    have huniq_top : ∀ x1 x2 : ZMod N,
        (3 : ZMod N) * x1 = y → (3 : ZMod N) * x2 = y →
        3 ^ b ∣ x1.val → 3 ^ b ∣ x2.val → x1 = x2 := by
      intro x1 x2 hx1 hx2 hd1 hd2
      have hN3 : N ∣ 3 * (x1 - x2).val := by
        have hzero : ((3 * (x1 - x2).val : ℕ) : ZMod N) = 0 := by
          push_cast; rw [ZMod.natCast_zmod_val, mul_sub, hx1, hx2, sub_self]
        exact (ZMod.natCast_eq_zero_iff _ _).mp hzero
      have hsub_dvd : 3 ^ b ∣ (x1 - x2).val := by
        have hhom := ZMod.castHom hN (ZMod (3 ^ b))
        have h1 : hhom x1 = 0 := by
          rw [← ZMod.natCast_zmod_val x1, map_natCast, ZMod.natCast_eq_zero_iff]; exact hd1
        have h2' : hhom x2 = 0 := by
          rw [← ZMod.natCast_zmod_val x2, map_natCast, ZMod.natCast_eq_zero_iff]; exact hd2
        have hcast : (((x1 - x2).val : ℕ) : ZMod (3 ^ b)) = 0 := by
          rw [← map_natCast hhom, ZMod.natCast_zmod_val, map_sub, h1, h2', sub_self]
        exact (ZMod.natCast_eq_zero_iff _ _).mp hcast
      rcases hN with ⟨m, hm⟩
      have hm3 : ¬ 3 ∣ m := by
        intro h3m
        apply hNmax
        rcases h3m with ⟨q, rfl⟩
        exact ⟨q, by rw [hm, pow_succ]; ring⟩
      have hcop : Nat.Coprime m 3 :=
        ((Nat.Prime.coprime_iff_not_dvd Nat.prime_three).mpr hm3).symm
      have hm_dvd : m ∣ (x1 - x2).val := by
        have h1 : m ∣ 3 * (x1 - x2).val := dvd_trans ⟨3 ^ b, by rw [hm]; ring⟩ hN3
        exact hcop.dvd_of_dvd_mul_left h1
      have hcop2 : Nat.Coprime (3 ^ b) m :=
        Nat.Coprime.pow_left b ((Nat.Prime.coprime_iff_not_dvd Nat.prime_three).mpr hm3)
      have hNdvd : N ∣ (x1 - x2).val := by
        have hmul_dvd : 3 ^ b * m ∣ (x1 - x2).val := hcop2.mul_dvd_of_dvd_of_dvd hsub_dvd hm_dvd
        exact hm.symm ▸ hmul_dvd
      have hzero : (x1 - x2).val = 0 := Nat.eq_zero_of_dvd_of_lt hNdvd (x1 - x2).val_lt
      have hsub0 : x1 - x2 = 0 := ZMod.val_injective N (by simp [hzero])
      exact sub_eq_zero.mp hsub0
    by_cases hodd : b % 2 = 1
    · -- Case 4: val3 b y.val = b and b is odd -> weight3 b y.val = 1
      have hwy : weight3 b y.val = 1 := by simp [weight3, hvy, hodd]
      have hbpos : 1 ≤ b := by omega
      have h3N : 3 ∣ N := dvd_trans (dvd_pow_self 3 (by omega)) hN
      by_cases hS3 : S.card ≤ 2
      · have hsum4 : (∑ x ∈ S, weight3 b x.val) ≤ S.card * 4 := by
          calc (∑ x ∈ S, weight3 b x.val) ≤ ∑ _x ∈ S, 4 :=
                Finset.sum_le_sum (fun x _ => weight3_le_four b x.val)
            _ = _ := by simp [Finset.sum_const]
        omega
      · have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
        rcases hSne with ⟨x0, hx0⟩
        have hx0_eq : (3 : ZMod N) * x0 = y := (Finset.mem_filter.mp hx0).2
        rcases hN with ⟨m, hm⟩
        have hm3 : ¬ 3 ∣ m := by
          intro h3m
          apply hNmax
          rcases h3m with ⟨q, rfl⟩
          exact ⟨q, by rw [hm, pow_succ]; ring⟩
        have hstep : 3 * (N / 3) = N := Nat.mul_div_cancel' h3N
        have h3b1 : 3 ^ (b - 1) ∣ x0.val := by
          have hv := hval3_eq x0 hx0_eq
          rw [hvy] at hv
          have : b - 1 ≤ val3 b x0.val := by omega
          exact (le_val3_iff b (b - 1) x0.val (by omega)).mp this
        rcases h3b1 with ⟨q, hq⟩
        have hN3_eq : N / 3 = 3 ^ (b - 1) * m := by
          have hpow : 3 ^ b = 3 * 3 ^ (b - 1) := by
            conv_lhs => rw [← Nat.sub_add_cancel hbpos, pow_succ']
          have : 3 * (N / 3) = 3 * (3 ^ (b - 1) * m) := by
            rw [hstep, hm, hpow]; ring
          exact Nat.mul_left_cancel (by decide : 0 < 3) this
        have hex_t : ∃ t : ℕ, t < 3 ∧ 3 ∣ q + t * m := by
          have hm_mod : m % 3 = 1 ∨ m % 3 = 2 := by omega
          rcases hm_mod with hm1 | hm2
          · by_cases hq0 : q % 3 = 0
            · exact ⟨0, by omega, by omega⟩
            · by_cases hq1 : q % 3 = 1
              · exact ⟨2, by omega, by omega⟩
              · exact ⟨1, by omega, by omega⟩
          · by_cases hq0 : q % 3 = 0
            · exact ⟨0, by omega, by omega⟩
            · by_cases hq1 : q % 3 = 1
              · exact ⟨1, by omega, by omega⟩
              · exact ⟨2, by omega, by omega⟩
        rcases hex_t with ⟨t, _, ht⟩
        let xtop : ZMod N := x0 + ((t * (N / 3) : ℕ) : ZMod N)
        have hxtop_mem : xtop ∈ S := by
          simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, xtop]
          rw [mul_add, hx0_eq]
          have hzero : (3 : ZMod N) * ((t * (N / 3) : ℕ) : ZMod N) = 0 := by
            have hcast : ((3 * (t * (N / 3)) : ℕ) : ZMod N) = 0 := by
              rw [ZMod.natCast_eq_zero_iff]
              exact ⟨t, by calc 3 * (t * (N / 3)) = t * (3 * (N / 3)) := by ring
                _ = N * t := by rw [hstep, mul_comm]⟩
            simpa [Nat.cast_mul] using hcast
          rw [hzero, add_zero]
        have hxtop_dvd : 3 ^ b ∣ xtop.val := by
          have hsum_dvd : 3 ^ b ∣ x0.val + t * (N / 3) := by
            rcases ht with ⟨r, hr⟩
            refine ⟨r, ?_⟩
            have hpow : 3 ^ b = 3 ^ (b - 1) * 3 := by
              conv_lhs => rw [← Nat.sub_add_cancel hbpos, pow_succ]
            rw [hq, hN3_eq, hpow]
            calc 3 ^ (b - 1) * q + t * (3 ^ (b - 1) * m)
                = 3 ^ (b - 1) * (q + t * m) := by ring
              _ = 3 ^ (b - 1) * (3 * r) := by rw [hr]
              _ = 3 ^ (b - 1) * 3 * r := by ring
          have hmod_eq : (x0.val + t * (N / 3)) % N = xtop.val := by
            have hcast : ((x0.val + t * (N / 3) : ℕ) : ZMod N) = xtop := by
              simp only [xtop, Nat.cast_add, ZMod.natCast_zmod_val]
            rw [← hcast, ZMod.val_natCast]
          rw [← hmod_eq]
          exact (Nat.dvd_mod_iff ⟨m, hm⟩).mpr hsum_dvd
        have hwtop : weight3 b xtop.val = 1 := by
          have hvt : val3 b xtop.val = b := (val3_eq_iff b xtop.val).mpr hxtop_dvd
          simp [weight3, hvt, hodd]
        have hsum_split : (∑ x ∈ S, weight3 b x.val) =
            weight3 b xtop.val + ∑ x ∈ S.erase xtop, weight3 b x.val :=
          (Finset.add_sum_erase S (fun x => weight3 b x.val) hxtop_mem).symm
        have herase_le : (∑ x ∈ S.erase xtop, weight3 b x.val) ≤ (S.erase xtop).card * 4 := by
          calc (∑ x ∈ S.erase xtop, weight3 b x.val)
              ≤ ∑ _x ∈ S.erase xtop, 4 :=
                Finset.sum_le_sum (fun x _ => weight3_le_four b x.val)
            _ = _ := by simp [Finset.sum_const]
        have herase_card : (S.erase xtop).card = S.card - 1 := Finset.card_erase_of_mem hxtop_mem
        omega
    · -- Case 3: val3 b y.val = b and b is even -> weight3 b y.val = 3
      have hwy : weight3 b y.val = 3 := by simp [weight3, hvy, hodd]
      let Stop := S.filter (fun x : ZMod N => 3 ^ b ∣ x.val)
      have hStop_card : Stop.card ≤ 1 := by
        refine Finset.card_le_one.mpr (fun x1 hx1 x2 hx2 => ?_)
        simp only [Stop, S, Finset.mem_filter, Finset.mem_univ, true_and] at hx1 hx2
        exact huniq_top x1 x2 hx1.1 hx2.1 hx1.2 hx2.2
      have hrest_zero : (∑ x ∈ S.filter (fun x : ZMod N => ¬ 3 ^ b ∣ x.val), weight3 b x.val) = 0 := by
        refine Finset.sum_eq_zero (fun x hx => ?_)
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hx
        have hv := hval3_eq x hx.1
        rw [hvy] at hv
        have hne_b : val3 b x.val ≠ b := fun h => hx.2 ((val3_eq_iff b x.val).mp h)
        have hle_b := val3_le b x.val
        have hvx : val3 b x.val = b - 1 := by omega
        have hlt_x : val3 b x.val < b := by omega
        have hodd_x : val3 b x.val % 2 ≠ 0 := by omega
        simp [weight3, hlt_x, hodd_x]
      have htop_le : (∑ x ∈ Stop, weight3 b x.val) ≤ 3 := by
        have hconst : ∀ x ∈ Stop, weight3 b x.val = 3 := by
          intro x hx
          simp only [Stop, S, Finset.mem_filter, Finset.mem_univ, true_and] at hx
          have hv := (val3_eq_iff b x.val).mpr hx.2
          simp [weight3, hv, hodd]
        rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul]
        omega
      have hsplit : (∑ x ∈ S, weight3 b x.val) =
          (∑ x ∈ Stop, weight3 b x.val) +
          (∑ x ∈ S.filter (fun x : ZMod N => ¬ 3 ^ b ∣ x.val), weight3 b x.val) :=
        (Finset.sum_filter_add_sum_filter_not S (fun x : ZMod N => 3 ^ b ∣ x.val) _).symm
      omega

/-- **Theorem 1 (Affirmative Resolution of Meng's Conjecture 10 for `d = 4`):**
For every positive integer `N` (even without `4 ∣ N`), every `{x, 2x, 3x}`-free subset
`A ⊆ ZMod N` satisfies `4 * A.card ≤ 3 * N`. -/
theorem card_le_three_fourths_of_multipleFree_four {N : ℕ} [NeZero N]
    (A : Finset (ZMod N)) (hA : IsMultipleFree 4 A) :
    4 * A.card ≤ 3 * N := by
  have hNpos : 0 < N := NeZero.pos N
  let b := N.factorization 3
  have hNb : 3 ^ b ∣ N := Nat.ordProj_dvd N 3
  have hNmax : ¬ 3 ^ (b + 1) ∣ N := by
    intro hdvd
    have hle := (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_three hNpos.ne').mp hdvd
    omega
  let B : Finset (ZMod N) := Finset.univ \ A
  have hAB : A.card + B.card = N := by
    have := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ A)
    simpa [B, ZMod.card, add_comm] using this
  have hcover : ∀ x : ZMod N,
      weight3 b x.val ≤
        (if x ∈ B then weight3 b x.val else 0) +
        (if (2 : ZMod N) * x ∈ B then weight3 b x.val else 0) +
        (if (3 : ZMod N) * x ∈ B then weight3 b x.val else 0) := by
    intro x
    rcases hA x with ⟨k, hk1, hk4, hknot⟩
    have hmemB : ((k : ZMod N) * x) ∈ B := by simp [B, hknot]
    have hk_cases : k = 1 ∨ k = 2 ∨ k = 3 := by omega
    rcases hk_cases with rfl | rfl | rfl
    · simp only [Nat.cast_one, one_mul] at hmemB
      simp only [hmemB, ↓reduceIte]; omega
    · simp only [Nat.cast_ofNat] at hmemB
      simp only [hmemB, ↓reduceIte]; omega
    · simp only [Nat.cast_ofNat] at hmemB
      simp only [hmemB, ↓reduceIte]; omega
  have hsum_le : (∑ x : ZMod N, weight3 b x.val) ≤
      (∑ x : ZMod N, if x ∈ B then weight3 b x.val else 0) +
      (∑ x : ZMod N, if (2 : ZMod N) * x ∈ B then weight3 b x.val else 0) +
      (∑ x : ZMod N, if (3 : ZMod N) * x ∈ B then weight3 b x.val else 0) := by
    calc (∑ x : ZMod N, weight3 b x.val)
        ≤ ∑ x : ZMod N, ((if x ∈ B then weight3 b x.val else 0) +
            (if (2 : ZMod N) * x ∈ B then weight3 b x.val else 0) +
            (if (3 : ZMod N) * x ∈ B then weight3 b x.val else 0)) :=
          Finset.sum_le_sum (fun x _ => hcover x)
      _ = _ := by simp only [Finset.sum_add_distrib]
  have hS1 : (∑ x : ZMod N, if x ∈ B then weight3 b x.val else 0) =
      ∑ y ∈ B, weight3 b y.val := by
    rw [← Finset.sum_filter]
    congr 1; ext x; simp
  have hS2 : (∑ x : ZMod N, if (2 : ZMod N) * x ∈ B then weight3 b x.val else 0) =
      ∑ y ∈ B, ∑ x ∈ Finset.univ.filter (fun x : ZMod N => (2 : ZMod N) * x = y), weight3 b x.val := by
    rw [← Finset.sum_filter]
    have hfib := Finset.sum_fiberwise_of_maps_to
      (s := Finset.univ.filter (fun x : ZMod N => (2 : ZMod N) * x ∈ B))
      (t := B) (g := fun x : ZMod N => (2 : ZMod N) * x)
      (f := fun x : ZMod N => weight3 b x.val)
      (fun x hx => (Finset.mem_filter.mp hx).2)
    rw [← hfib]
    refine Finset.sum_congr rfl (fun y hy => ?_)
    congr 1; ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h => h.2, fun h => ⟨h.symm ▸ hy, h⟩⟩
  have hS3 : (∑ x : ZMod N, if (3 : ZMod N) * x ∈ B then weight3 b x.val else 0) =
      ∑ y ∈ B, ∑ x ∈ Finset.univ.filter (fun x : ZMod N => (3 : ZMod N) * x = y), weight3 b x.val := by
    rw [← Finset.sum_filter]
    have hfib := Finset.sum_fiberwise_of_maps_to
      (s := Finset.univ.filter (fun x : ZMod N => (3 : ZMod N) * x ∈ B))
      (t := B) (g := fun x : ZMod N => (3 : ZMod N) * x)
      (f := fun x : ZMod N => weight3 b x.val)
      (fun x hx => (Finset.mem_filter.mp hx).2)
    rw [← hfib]
    refine Finset.sum_congr rfl (fun y hy => ?_)
    congr 1; ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h => h.2, fun h => ⟨h.symm ▸ hy, h⟩⟩
  have htotal : 3 * N ≤ 12 * B.card := by
    calc 3 * N
        = ∑ x : ZMod N, weight3 b x.val := (sum_weight3_eq_three_mul b hNb).symm
      _ ≤ (∑ y ∈ B, weight3 b y.val) +
          (∑ y ∈ B, ∑ x ∈ Finset.univ.filter (fun x : ZMod N => (2 : ZMod N) * x = y), weight3 b x.val) +
          (∑ y ∈ B, ∑ x ∈ Finset.univ.filter (fun x : ZMod N => (3 : ZMod N) * x = y), weight3 b x.val) := by
            rw [← hS1, ← hS2, ← hS3]; exact hsum_le
      _ = ∑ y ∈ B, (weight3 b y.val +
            (∑ x ∈ Finset.univ.filter (fun x : ZMod N => (2 : ZMod N) * x = y), weight3 b x.val) +
            (∑ x ∈ Finset.univ.filter (fun x : ZMod N => (3 : ZMod N) * x = y), weight3 b x.val)) := by
            simp only [Finset.sum_add_distrib]
      _ ≤ ∑ _y ∈ B, 12 := Finset.sum_le_sum (fun y _ => weight3_hit_bound hNb hNmax y)
      _ = 12 * B.card := by simp [Finset.sum_const, mul_comm]
  omega

/-- **Theorem 2 (Affirmative Resolution of Meng's Conjecture 4 for `d = 4`):**
For every positive integer `N` (in particular whenever `4 ∣ N`), every `4`-cube-free subset
`A ⊆ ZMod N` satisfies `4 * A.card ≤ 3 * N`. -/
theorem card_le_three_fourths_of_cubeFree_four {N : ℕ} [NeZero N]
    (A : Finset (ZMod N)) (hA : IsCubeFree 4 A) :
    4 * A.card ≤ 3 * N := by
  by_cases hmult : IsMultipleFree 4 A
  · exact card_le_three_fourths_of_multipleFree_four A hmult
  · unfold IsMultipleFree at hmult
    push Not at hmult
    rcases hmult with ⟨x, hx⟩
    have hx1 : x ∈ A := by simpa using hx 1 (by omega) (by omega)
    have hx2 : (2 : ZMod N) * x ∈ A := by simpa using hx 2 (by omega) (by omega)
    have hx3 : (3 : ZMod N) * x ∈ A := by simpa using hx 3 (by omega) (by omega)
    let B : Finset (ZMod N) := Finset.univ \ A
    have hAB : A.card + B.card = N := by
      have := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ A)
      simpa [B, ZMod.card, add_comm] using this
    have hcover : ∀ y : ZMod N,
        1 ≤ (if y ∈ B then 1 else 0) +
            (if y + x ∈ B then 1 else 0) +
            (if y + (2 : ZMod N) * x ∈ B then 1 else 0) +
            (if y + (3 : ZMod N) * x ∈ B then 1 else 0) := by
      intro y
      by_contra hlt
      have hy0 : y ∈ A := by
        by_contra h; have : y ∈ B := by simp [B, h]
        simp [this] at hlt
      have hy1 : y + x ∈ A := by
        by_contra h; have : y + x ∈ B := by simp [B, h]
        simp [this] at hlt
      have hy2 : y + (2 : ZMod N) * x ∈ A := by
        by_contra h; have : y + (2 : ZMod N) * x ∈ B := by simp [B, h]
        simp [this] at hlt
      have hy3 : y + (3 : ZMod N) * x ∈ A := by
        by_contra h; have : y + (3 : ZMod N) * x ∈ B := by simp [B, h]
        simp [this] at hlt
      let a : Fin 4 → ZMod N := ![x, x, x, y]
      rcases hA a with ⟨I, hIne, hInot⟩
      apply hInot
      let I0 := I.erase (3 : Fin 4)
      have hcard0 : I0.card ≤ 3 := by
        have hsub : I0 ⊆ ({0, 1, 2} : Finset (Fin 4)) := by
          intro i hi
          have hne : i ≠ 3 := (Finset.mem_erase.mp hi).1
          fin_cases i <;> simp_all
        exact (Finset.card_le_card hsub).trans (by decide)
      have hsum0 : (∑ i ∈ I0, a i) = (I0.card : ZMod N) * x := by
        have hconst : ∀ i ∈ I0, a i = x := by
          intro i hi
          have hne : i ≠ 3 := (Finset.mem_erase.mp hi).1
          fin_cases i <;> simp_all [a]
        rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
      by_cases h3 : (3 : Fin 4) ∈ I
      · have hsumI : (∑ i ∈ I, a i) = y + (I0.card : ZMod N) * x := by
          rw [← Finset.add_sum_erase I a h3]
          have ha3 : a 3 = y := rfl
          rw [ha3, hsum0]
        rw [hsumI]
        have hcases : I0.card = 0 ∨ I0.card = 1 ∨ I0.card = 2 ∨ I0.card = 3 := by omega
        rcases hcases with hc | hc | hc | hc
        · simp [hc, hy0]
        · simp [hc, hy1]
        · simp [hc, hy2]
        · simp [hc, hy3]
      · have hI0eq : I0 = I := Finset.erase_eq_of_notMem h3
        have hpos : 0 < I0.card := by rw [hI0eq]; exact Finset.Nonempty.card_pos hIne
        rw [← hI0eq, hsum0]
        have hcases : I0.card = 1 ∨ I0.card = 2 ∨ I0.card = 3 := by omega
        rcases hcases with hc | hc | hc
        · simp [hc, hx1]
        · simp [hc, hx2]
        · simp [hc, hx3]
    have htrans : ∀ c : ZMod N, (∑ y : ZMod N, if y + c ∈ B then (1 : ℕ) else 0) = B.card := by
      intro c
      have hbij : (∑ y : ZMod N, if y + c ∈ B then (1 : ℕ) else 0) =
          ∑ z : ZMod N, if z ∈ B then (1 : ℕ) else 0 :=
        Fintype.sum_equiv (Equiv.addRight c) _ _ (fun _ => rfl)
      rw [hbij, ← Finset.sum_filter]
      simp
    have htotal : N ≤ 4 * B.card := by
      calc N = ∑ _y : ZMod N, (1 : ℕ) := by simp [ZMod.card]
        _ ≤ ∑ y : ZMod N, ((if y ∈ B then 1 else 0) +
              (if y + x ∈ B then 1 else 0) +
              (if y + (2 : ZMod N) * x ∈ B then 1 else 0) +
              (if y + (3 : ZMod N) * x ∈ B then 1 else 0)) :=
            Finset.sum_le_sum (fun y _ => hcover y)
        _ = (∑ y : ZMod N, if y + 0 ∈ B then 1 else 0) +
            (∑ y : ZMod N, if y + x ∈ B then 1 else 0) +
            (∑ y : ZMod N, if y + (2 : ZMod N) * x ∈ B then 1 else 0) +
            (∑ y : ZMod N, if y + (3 : ZMod N) * x ∈ B then 1 else 0) := by
            simp [Finset.sum_add_distrib]
        _ = 4 * B.card := by
            rw [htrans 0, htrans x, htrans ((2 : ZMod N) * x), htrans ((3 : ZMod N) * x)]
            ring
    omega

/-! ## Part 2: Complete Refutation of Meng's Conjecture 10 for EVERY `d ≥ 5` -/

/-- The July 2026 counterexample of @hypnopump at `(d, N) = (5, 40)`:
`A = ZMod 40 \ {0, 4, 12, 20, 24, 28, 36}` is `{x, 2x, 3x, 4x}`-free and has size `33 > 32`. -/
def counterexample40 : Finset (ZMod 40) :=
  Finset.univ \ ({0, 4, 12, 20, 24, 28, 36} : Finset (ZMod 40))

lemma isMultipleFree_of_Ico {N d : ℕ} {A : Finset (ZMod N)}
    (h : ∀ x : ZMod N, ∃ k ∈ Finset.Ico 1 d, ((k : ZMod N) * x) ∉ A) :
    IsMultipleFree d A := by
  intro x
  rcases h x with ⟨k, hk, hnot⟩
  rw [Finset.mem_Ico] at hk
  exact ⟨k, hk.1, hk.2, hnot⟩

theorem counterexample40_spec :
    5 ∣ 40 ∧ IsMultipleFree 5 counterexample40 ∧
    counterexample40.card = 33 ∧ 5 * counterexample40.card > 4 * 40 := by
  refine ⟨by decide, isMultipleFree_of_Ico (by decide), by decide, by decide⟩

/-- Helper: exact divisibility by `2^j` (i.e. `2^j ∣ n ∧ ¬ 2^(j+1) ∣ n`) when `2^(j+1) ∣ N`. -/
lemma card_filter_exact_pow2 {N j : ℕ} [NeZero N] (hN : 2 ^ (j + 1) ∣ N) :
    (Finset.univ.filter (fun x : ZMod N => 2 ^ j ∣ x.val ∧ ¬ 2 ^ (j + 1) ∣ x.val)).card =
      N / 2 ^ (j + 1) := by
  have h1 : 2 ^ j ∣ N := dvd_trans (Nat.pow_dvd_pow 2 (Nat.le_succ j)) hN
  have hsub : Finset.univ.filter (fun x : ZMod N => 2 ^ (j + 1) ∣ x.val) ⊆
      Finset.univ.filter (fun x : ZMod N => 2 ^ j ∣ x.val) := by
    intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    exact dvd_trans (Nat.pow_dvd_pow 2 (Nat.le_succ j)) hx
  have hfilt : Finset.univ.filter (fun x : ZMod N => 2 ^ j ∣ x.val ∧ ¬ 2 ^ (j + 1) ∣ x.val) =
      (Finset.univ.filter (fun x : ZMod N => 2 ^ j ∣ x.val)) \
      (Finset.univ.filter (fun x : ZMod N => 2 ^ (j + 1) ∣ x.val)) := by
    ext x; simp
  rw [hfilt, Finset.card_sdiff_of_subset hsub,
    card_filter_dvd_val (by positivity) h1,
    card_filter_dvd_val (by positivity) hN]
  have hdiv : N / 2 ^ j = 2 * (N / 2 ^ (j + 1)) := by
    rcases hN with ⟨q, rfl⟩
    rw [pow_succ, mul_assoc, Nat.mul_div_cancel_left _ (by positivity : 0 < 2 ^ j),
      ← mul_assoc, Nat.mul_div_cancel_left _ (by positivity : 0 < 2 ^ j * 2)]
  omega

/-- Helper: `3 ∣ x.val ∧ 2^j ∣ x.val ∧ ¬ 2^(j+1) ∣ x.val` count when `3 * 2^(j+1) ∣ N`. -/
lemma card_filter_three_exact_pow2 {N j : ℕ} [NeZero N] (hN : 3 * 2 ^ (j + 1) ∣ N) :
    (Finset.univ.filter (fun x : ZMod N =>
        3 ∣ x.val ∧ 2 ^ j ∣ x.val ∧ ¬ 2 ^ (j + 1) ∣ x.val)).card =
      N / (3 * 2 ^ (j + 1)) := by
  have hcop1 : Nat.Coprime 3 (2 ^ j) := Nat.Coprime.pow_right j (by decide : Nat.Coprime 3 2)
  have hcop2 : Nat.Coprime 3 (2 ^ (j + 1)) :=
    Nat.Coprime.pow_right (j + 1) (by decide : Nat.Coprime 3 2)
  have h1 : 3 * 2 ^ j ∣ N :=
    dvd_trans (mul_dvd_mul_left 3 (Nat.pow_dvd_pow 2 (Nat.le_succ j))) hN
  have hsub : Finset.univ.filter (fun x : ZMod N => 3 * 2 ^ (j + 1) ∣ x.val) ⊆
      Finset.univ.filter (fun x : ZMod N => 3 * 2 ^ j ∣ x.val) := by
    intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    exact dvd_trans (mul_dvd_mul_left 3 (Nat.pow_dvd_pow 2 (Nat.le_succ j))) hx
  have hfilt : Finset.univ.filter (fun x : ZMod N =>
        3 ∣ x.val ∧ 2 ^ j ∣ x.val ∧ ¬ 2 ^ (j + 1) ∣ x.val) =
      (Finset.univ.filter (fun x : ZMod N => 3 * 2 ^ j ∣ x.val)) \
      (Finset.univ.filter (fun x : ZMod N => 3 * 2 ^ (j + 1) ∣ x.val)) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, true_and]
    have hiff1 : 3 * 2 ^ j ∣ x.val ↔ 3 ∣ x.val ∧ 2 ^ j ∣ x.val :=
      ⟨fun h => ⟨dvd_trans (dvd_mul_right _ _) h, dvd_trans (dvd_mul_left _ _) h⟩,
       fun h => hcop1.mul_dvd_of_dvd_of_dvd h.1 h.2⟩
    have hiff2 : 3 * 2 ^ (j + 1) ∣ x.val ↔ 3 ∣ x.val ∧ 2 ^ (j + 1) ∣ x.val :=
      ⟨fun h => ⟨dvd_trans (dvd_mul_right _ _) h, dvd_trans (dvd_mul_left _ _) h⟩,
       fun h => hcop2.mul_dvd_of_dvd_of_dvd h.1 h.2⟩
    rw [hiff1, hiff2]
    tauto
  rw [hfilt, Finset.card_sdiff_of_subset hsub,
    card_filter_dvd_val (by positivity) h1,
    card_filter_dvd_val (by positivity) hN]
  have hdiv : N / (3 * 2 ^ j) = 2 * (N / (3 * 2 ^ (j + 1))) := by
    rcases hN with ⟨q, rfl⟩
    have hrew : 3 * 2 ^ (j + 1) * q = (3 * 2 ^ j) * (2 * q) := by rw [pow_succ]; ring
    rw [hrew, Nat.mul_div_cancel_left _ (by positivity : 0 < 3 * 2 ^ j),
      ← hrew, Nat.mul_div_cancel_left _ (by positivity : 0 < 3 * 2 ^ (j + 1))]
  omega

/-- Helper: given `n` not divisible by `2^L`, find `v < L` with `2^v ∣ n ∧ ¬ 2^(v+1) ∣ n`. -/
lemma exists_exact_pow2_lt {n L : ℕ} (h : ¬ 2 ^ L ∣ n) :
    ∃ v : ℕ, v < L ∧ 2 ^ v ∣ n ∧ ¬ 2 ^ (v + 1) ∣ n := by
  induction L with
  | zero => exfalso; exact h (by simp)
  | succ L ih =>
    by_cases hL : 2 ^ L ∣ n
    · exact ⟨L, Nat.lt_succ_self L, hL, h⟩
    · rcases ih hL with ⟨v, hvL, hd1, hd2⟩
      exact ⟨v, Nat.lt_succ_of_lt hvL, hd1, hd2⟩

/-- Helper: lifting divisibility of `k * x.val` to `((k : ZMod N) * x).val`. -/
lemma dvd_val_mul_iff {N m k : ℕ} [NeZero N] (hmN : m ∣ N) (x : ZMod N) :
    m ∣ ((k : ZMod N) * x).val ↔ m ∣ k * x.val := by
  have hmod : ((k : ZMod N) * x).val = (k * x.val) % N := by
    have hcast : ((k * x.val : ℕ) : ZMod N) = (k : ZMod N) * x := by
      push_cast; rw [ZMod.natCast_zmod_val]
    rw [← hcast, ZMod.val_natCast]
  rw [hmod]
  exact Nat.dvd_mod_iff hmN

/-- **Case A of the Universal Refutation:**
For `m ≥ 3` and `2^(m-1) < d ≤ 2^m - 2`, taking `N = 2^(2m) * d` yields a
`{x, 2x, ..., (d-1)x}`-free subset `A ⊆ ZMod N` with `d * A.card > (d - 1) * N`. -/
theorem refutation_case_A {d m : ℕ} (hm : 3 ≤ m)
    (hdlo : 2 ^ (m - 1) < d) (hdhi : d + 2 ≤ 2 ^ m) :
    ∃ (N : ℕ) (_ : NeZero N) (A : Finset (ZMod N)),
      d ∣ N ∧ IsMultipleFree d A ∧ d * A.card > (d - 1) * N := by
  let N := 2 ^ (2 * m) * d
  have h1d : 1 < d := by
    have : 2 ^ 2 ≤ 2 ^ (m - 1) := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  have hdpos : 0 < d := by omega
  have hNpos : 0 < N := by positivity
  have : NeZero N := ⟨hNpos.ne'⟩
  let B1 : Finset (ZMod N) :=
    Finset.univ.filter (fun x : ZMod N => 2 ^ (m - 1) ∣ x.val ∧ ¬ 2 ^ m ∣ x.val)
  let B2 : Finset (ZMod N) :=
    Finset.univ.filter (fun x : ZMod N => 2 ^ (2 * m - 1) ∣ x.val)
  let B : Finset (ZMod N) := B1 ∪ B2
  let A : Finset (ZMod N) := Finset.univ \ B
  refine ⟨N, inferInstance, A, dvd_mul_left d _, ?_, ?_⟩
  · intro x
    by_cases htop : 2 ^ (2 * m - 1) ∣ x.val
    · refine ⟨1, le_rfl, h1d, ?_⟩
      simp only [A, Finset.mem_sdiff, Finset.mem_univ, true_and, not_not, Nat.cast_one, one_mul]
      exact Finset.mem_union_right B1 (by simp [B2, htop])
    · rcases exists_exact_pow2_lt htop with ⟨v, hvlt, hd1, hd2⟩
      by_cases hv : v ≤ m - 1
      · let k := 2 ^ (m - 1 - v)
        have hk1 : 1 ≤ k := Nat.one_le_pow _ _ (by decide)
        have hkd : k < d := lt_of_le_of_lt (Nat.pow_le_pow_right (by decide) (by omega)) hdlo
        refine ⟨k, hk1, hkd, ?_⟩
        simp only [A, Finset.mem_sdiff, Finset.mem_univ, true_and, not_not]
        apply Finset.mem_union_left B2
        simp only [B1, Finset.mem_filter, Finset.mem_univ, true_and]
        have hmN : 2 ^ m ∣ N :=
          dvd_trans (Nat.pow_dvd_pow 2 (by omega : m ≤ 2 * m)) (dvd_mul_right _ d)
        have hm1N : 2 ^ (m - 1) ∣ N :=
          dvd_trans (Nat.pow_dvd_pow 2 (by omega : m - 1 ≤ m)) hmN
        rw [dvd_val_mul_iff hm1N, dvd_val_mul_iff hmN]
        constructor
        · have hpow : 2 ^ (m - 1) = k * 2 ^ v := by
            simp only [k, ← pow_add]; congr 1; omega
          rw [hpow]; exact mul_dvd_mul_left k hd1
        · intro hbad
          apply hd2
          have hpow : 2 ^ m = k * 2 ^ (v + 1) := by
            simp only [k, ← pow_add]; congr 1; omega
          rw [hpow] at hbad
          exact (mul_dvd_mul_iff_left (by positivity : k ≠ 0)).mp hbad
      · let k := 2 ^ (2 * m - 1 - v)
        have hk1 : 1 ≤ k := Nat.one_le_pow _ _ (by decide)
        have hkd : k < d := lt_of_le_of_lt (Nat.pow_le_pow_right (by decide) (by omega)) hdlo
        refine ⟨k, hk1, hkd, ?_⟩
        simp only [A, Finset.mem_sdiff, Finset.mem_univ, true_and, not_not]
        apply Finset.mem_union_right B1
        simp only [B2, Finset.mem_filter, Finset.mem_univ, true_and]
        have h2m1N : 2 ^ (2 * m - 1) ∣ N :=
          dvd_trans (Nat.pow_dvd_pow 2 (by omega : 2 * m - 1 ≤ 2 * m)) (dvd_mul_right _ d)
        rw [dvd_val_mul_iff h2m1N]
        have hpow : 2 ^ (2 * m - 1) = k * 2 ^ v := by
          simp only [k, ← pow_add]; congr 1; omega
        rw [hpow]; exact mul_dvd_mul_left k hd1
  · have hdisj : Disjoint B1 B2 := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      simp only [B1, B2, Finset.mem_filter, Finset.mem_univ, true_and] at hx1 hx2
      exact hx1.2 (dvd_trans (Nat.pow_dvd_pow 2 (by omega : m ≤ 2 * m - 1)) hx2)
    have hB1 : B1.card = 2 ^ m * d := by
      have hm_eq : m - 1 + 1 = m := by omega
      have hN_m : 2 ^ (m - 1 + 1) ∣ N := by
        rw [hm_eq]; exact dvd_trans (Nat.pow_dvd_pow 2 (by omega : m ≤ 2 * m)) (dvd_mul_right _ d)
      have hc := card_filter_exact_pow2 (N := N) (j := m - 1) hN_m
      rw [hm_eq] at hc
      have hdiv : N / 2 ^ m = 2 ^ m * d := by
        simp only [N]
        have hrew : 2 ^ (2 * m) * d = 2 ^ m * (2 ^ m * d) := by
          rw [two_mul, pow_add]; ring
        rw [hrew, Nat.mul_div_cancel_left _ (by positivity)]
      rw [← hdiv]; exact hc
    have hB2 : B2.card = 2 * d := by
      have hN_2m1 : 2 ^ (2 * m - 1) ∣ N :=
        dvd_trans (Nat.pow_dvd_pow 2 (by omega : 2 * m - 1 ≤ 2 * m)) (dvd_mul_right _ d)
      rw [card_filter_dvd_val (by positivity) hN_2m1]
      simp only [N]
      have hrew : 2 ^ (2 * m) * d = 2 ^ (2 * m - 1) * (2 * d) := by
        have hpow : 2 ^ (2 * m) = 2 ^ (2 * m - 1) * 2 := by
          conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ 2 * m), pow_succ]
        rw [hpow]; ring
      rw [hrew, Nat.mul_div_cancel_left _ (by positivity)]
    have hBcard : B.card = (2 ^ m + 2) * d := by
      rw [Finset.card_union_of_disjoint hdisj, hB1, hB2]; ring
    have hAcard : A.card + B.card = N := by
      have := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ B)
      simpa [A, ZMod.card] using this
    have hlt : B.card < 2 ^ (2 * m) := by
      rw [hBcard]
      have hM : 4 ≤ 2 ^ m := by
        have : 2 ^ 2 ≤ 2 ^ m := Nat.pow_le_pow_right (by decide) (by omega)
        simpa using this
      have h2m : 2 ^ (2 * m) = 2 ^ m * 2 ^ m := by rw [two_mul, pow_add]
      rw [h2m]
      nlinarith
    have hmul : d * B.card < N := by
      have h1 : d * B.card < 2 ^ (2 * m) * d := by
        rw [mul_comm d B.card]; exact (Nat.mul_lt_mul_right hdpos).mpr hlt
      exact h1
    have hAeq : d * A.card + d * B.card = d * N := by rw [← mul_add, hAcard]
    have hdm1 : (d - 1) * N + N = d * N := by
      cases d with
      | zero => omega
      | succ d' => simp [Nat.succ_mul]
    omega

/-- **Case B of the Universal Refutation:**
For `m ≥ 3` and `d ∈ {2^m - 1, 2^m}`, setting `r = m - 1 ≥ 2`, `R = 2^r`, and `N = 3 * R^4 * d`,
there is a `{x, 2x, ..., (d-1)x}`-free subset `A ⊆ ZMod N` with `d * A.card > (d - 1) * N`. -/
theorem refutation_case_B {d m : ℕ} (hm : 3 ≤ m)
    (hdlo : 2 ^ m - 1 ≤ d) (hdhi : d ≤ 2 ^ m) :
    ∃ (N : ℕ) (_ : NeZero N) (A : Finset (ZMod N)),
      d ∣ N ∧ IsMultipleFree d A ∧ d * A.card > (d - 1) * N := by
  let r := m - 1
  have hr : 2 ≤ r := by omega
  have hrm : r + 1 = m := by omega
  let N := 3 * 2 ^ (4 * r) * d
  have h1d : 1 < d := by
    have : 2 ^ 3 ≤ 2 ^ m := Nat.pow_le_pow_right (by decide) hm
    omega
  have hdpos : 0 < d := by omega
  have hNpos : 0 < N := by positivity
  have : NeZero N := ⟨hNpos.ne'⟩
  have h3mul : 3 * 2 ^ (r - 1) < d := by
    have hR : 2 ^ (r - 1) * 4 = 2 ^ m := by
      have : 2 ^ m = 2 ^ (r - 1 + 2) := by congr 1; omega
      rw [this, pow_add]; ring
    have hge2 : 2 ≤ 2 ^ (r - 1) := by
      have : 2 ^ 1 ≤ 2 ^ (r - 1) := Nat.pow_le_pow_right (by decide) (by omega)
      simpa using this
    omega
  let L1 : Finset (ZMod N) :=
    Finset.univ.filter (fun x : ZMod N => 3 ∣ x.val ∧ 2 ^ (r - 1) ∣ x.val ∧ ¬ 2 ^ r ∣ x.val)
  let L2 : Finset (ZMod N) :=
    Finset.univ.filter (fun x : ZMod N => 3 ∣ x.val ∧ 2 ^ (2 * r - 1) ∣ x.val ∧ ¬ 2 ^ (2 * r) ∣ x.val)
  let L3 : Finset (ZMod N) :=
    Finset.univ.filter (fun x : ZMod N => 3 ∣ x.val ∧ 2 ^ (3 * r - 1) ∣ x.val ∧ ¬ 2 ^ (3 * r) ∣ x.val)
  let L4 : Finset (ZMod N) :=
    Finset.univ.filter (fun x : ZMod N => 2 ^ (4 * r - 1) ∣ x.val)
  let B : Finset (ZMod N) := L1 ∪ L2 ∪ L3 ∪ L4
  let A : Finset (ZMod N) := Finset.univ \ B
  refine ⟨N, inferInstance, A, dvd_mul_left d _, ?_, ?_⟩
  · intro x
    by_cases htop : 2 ^ (4 * r - 1) ∣ x.val
    · refine ⟨1, le_rfl, h1d, ?_⟩
      simp only [A, Finset.mem_sdiff, Finset.mem_univ, true_and, not_not, Nat.cast_one, one_mul]
      exact Finset.mem_union_right _ (by simp [L4, htop])
    · rcases exists_exact_pow2_lt htop with ⟨v, hvlt, hd1, hd2⟩
      have hit_layer : ∀ (q : ℕ), 1 ≤ q → q ≤ 3 → (q - 1) * r ≤ v → v ≤ q * r - 1 →
          ∃ k : ℕ, 1 ≤ k ∧ k < d ∧
            3 ∣ ((k : ZMod N) * x).val ∧
            2 ^ (q * r - 1) ∣ ((k : ZMod N) * x).val ∧
            ¬ 2 ^ (q * r) ∣ ((k : ZMod N) * x).val := by
        intro q hq1 hq3 hvlo hvhi
        have hqr_ge : r ≤ q * r := Nat.le_mul_of_pos_left r (by omega)
        have hqr_le : q * r ≤ 3 * r := Nat.mul_le_mul_right r hq3
        have hqr_sub : (q - 1) * r + r = q * r := by
          rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel hq1]
        let s := q * r - 1 - v
        have hs : s ≤ r - 1 := by omega
        have h3N : 3 ∣ N := dvd_mul_of_dvd_left (dvd_mul_right 3 _) d
        have h2qrN : 2 ^ (q * r) ∣ N :=
          dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (Nat.pow_dvd_pow 2 (by omega : q * r ≤ 4 * r)) 3) d
        have h2qr1N : 2 ^ (q * r - 1) ∣ N :=
          dvd_trans (Nat.pow_dvd_pow 2 (Nat.sub_le _ _)) h2qrN
        by_cases hx3 : 3 ∣ x.val
        · let k := 2 ^ s
          have hk1 : 1 ≤ k := Nat.one_le_pow _ _ (by decide)
          have hkd : k < d := by
            have hle : k ≤ 2 ^ (r - 1) := Nat.pow_le_pow_right (by decide) hs
            omega
          refine ⟨k, hk1, hkd, ?_, ?_, ?_⟩
          · rw [dvd_val_mul_iff h3N]; exact dvd_mul_of_dvd_right hx3 k
          · rw [dvd_val_mul_iff h2qr1N]
            have hpow : 2 ^ (q * r - 1) = k * 2 ^ v := by
              simp only [k, s, ← pow_add]; congr 1; omega
            rw [hpow]; exact mul_dvd_mul_left k hd1
          · rw [dvd_val_mul_iff h2qrN]
            intro hbad; apply hd2
            have hpow : 2 ^ (q * r) = k * 2 ^ (v + 1) := by
              simp only [k, s, ← pow_add]; congr 1; omega
            rw [hpow] at hbad
            exact (mul_dvd_mul_iff_left (by positivity : k ≠ 0)).mp hbad
        · let k := 3 * 2 ^ s
          have hk1 : 1 ≤ k := Nat.mul_pos (by decide) (by positivity)
          have hkd : k < d := by
            have hle : 2 ^ s ≤ 2 ^ (r - 1) := Nat.pow_le_pow_right (by decide) hs
            have : k ≤ 3 * 2 ^ (r - 1) := Nat.mul_le_mul_left 3 hle
            omega
          refine ⟨k, hk1, hkd, ?_, ?_, ?_⟩
          · rw [dvd_val_mul_iff h3N]
            exact dvd_mul_of_dvd_left (dvd_mul_right 3 _) x.val
          · rw [dvd_val_mul_iff h2qr1N]
            have hpow : 2 ^ (q * r - 1) = 2 ^ s * 2 ^ v := by
              simp only [s, ← pow_add]; congr 1; omega
            rw [hpow]
            have hrew : k * x.val = 3 * (2 ^ s * x.val) := by simp only [k]; ring
            rw [hrew]
            exact dvd_mul_of_dvd_right (mul_dvd_mul_left (2 ^ s) hd1) 3
          · rw [dvd_val_mul_iff h2qrN]
            intro hbad; apply hd2
            have hrew : k * x.val = 3 * (2 ^ s * x.val) := by simp only [k]; ring
            rw [hrew] at hbad
            have hcop : Nat.Coprime (2 ^ (q * r)) 3 :=
              Nat.Coprime.pow_left _ (by decide : Nat.Coprime 2 3)
            have hbad2 : 2 ^ (q * r) ∣ 2 ^ s * x.val := hcop.dvd_of_dvd_mul_left hbad
            have hpow : 2 ^ (q * r) = 2 ^ s * 2 ^ (v + 1) := by
              simp only [s, ← pow_add]; congr 1; omega
            rw [hpow] at hbad2
            exact (mul_dvd_mul_iff_left (by positivity : 2 ^ s ≠ 0)).mp hbad2
      by_cases hv1 : v ≤ r - 1
      · rcases hit_layer 1 le_rfl (by decide) (by omega) (by omega) with ⟨k, hk1, hkd, h3, h2a, h2b⟩
        rw [one_mul] at h2a h2b
        refine ⟨k, hk1, hkd, ?_⟩
        simp only [A, Finset.mem_sdiff, Finset.mem_univ, true_and, not_not, B]
        exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
          (by simp [L1, h3, h2a, h2b])))
      · by_cases hv2 : v ≤ 2 * r - 1
        · rcases hit_layer 2 (by decide) (by decide) (by omega) (by omega) with ⟨k, hk1, hkd, h3, h2a, h2b⟩
          refine ⟨k, hk1, hkd, ?_⟩
          simp only [A, Finset.mem_sdiff, Finset.mem_univ, true_and, not_not, B]
          exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
            (by simp [L2, h3, h2a, h2b])))
        · by_cases hv3 : v ≤ 3 * r - 1
          · rcases hit_layer 3 (by decide) le_rfl (by omega) (by omega) with ⟨k, hk1, hkd, h3, h2a, h2b⟩
            refine ⟨k, hk1, hkd, ?_⟩
            simp only [A, Finset.mem_sdiff, Finset.mem_univ, true_and, not_not, B]
            exact Finset.mem_union_left _ (Finset.mem_union_right _
              (by simp [L3, h3, h2a, h2b]))
          · let k := 2 ^ (4 * r - 1 - v)
            have hk1 : 1 ≤ k := Nat.one_le_pow _ _ (by decide)
            have hkd : k < d := by
              have hle : k ≤ 2 ^ (r - 1) := Nat.pow_le_pow_right (by decide) (by omega)
              omega
            refine ⟨k, hk1, hkd, ?_⟩
            simp only [A, Finset.mem_sdiff, Finset.mem_univ, true_and, not_not, B]
            apply Finset.mem_union_right
            simp only [L4, Finset.mem_filter, Finset.mem_univ, true_and]
            have h4r1N : 2 ^ (4 * r - 1) ∣ N :=
              dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (Nat.pow_dvd_pow 2 (by omega)) 3) d
            rw [dvd_val_mul_iff h4r1N]
            have hpow : 2 ^ (4 * r - 1) = k * 2 ^ v := by
              simp only [k, ← pow_add]; congr 1; omega
            rw [hpow]; exact mul_dvd_mul_left k hd1
  · let R := 2 ^ r
    have hR4 : 4 ≤ R := by
      have : 2 ^ 2 ≤ 2 ^ r := Nat.pow_le_pow_right (by decide) hr
      simpa [R] using this
    have hL1 : L1.card = R ^ 3 * d := by
      have hrew : r - 1 + 1 = r := by omega
      have hN1 : 3 * 2 ^ (r - 1 + 1) ∣ N := by
        rw [hrew]
        exact dvd_mul_of_dvd_left (mul_dvd_mul_left 3 (Nat.pow_dvd_pow 2 (by omega))) d
      have hc := card_filter_three_exact_pow2 (N := N) (j := r - 1) hN1
      rw [hrew] at hc
      rw [hc]
      simp only [N, R]
      have hpow : 3 * 2 ^ (4 * r) * d = (3 * 2 ^ r) * ((2 ^ r) ^ 3 * d) := by
        rw [← pow_mul]; ring_nf
      rw [hpow, Nat.mul_div_cancel_left _ (by positivity)]
    have hL2 : L2.card = R ^ 2 * d := by
      have hrew : 2 * r - 1 + 1 = 2 * r := by omega
      have hN2 : 3 * 2 ^ (2 * r - 1 + 1) ∣ N := by
        rw [hrew]
        exact dvd_mul_of_dvd_left (mul_dvd_mul_left 3 (Nat.pow_dvd_pow 2 (by omega))) d
      have hc := card_filter_three_exact_pow2 (N := N) (j := 2 * r - 1) hN2
      rw [hrew] at hc
      rw [hc]
      simp only [N, R]
      have hpow : 3 * 2 ^ (4 * r) * d = (3 * 2 ^ (2 * r)) * ((2 ^ r) ^ 2 * d) := by
        rw [← pow_mul]
        have : 2 ^ (4 * r) = 2 ^ (2 * r) * 2 ^ (2 * r) := by rw [← pow_add]; congr 1; omega
        rw [this]; ring
      rw [hpow, Nat.mul_div_cancel_left _ (by positivity)]
    have hL3 : L3.card = R * d := by
      have hrew : 3 * r - 1 + 1 = 3 * r := by omega
      have hN3 : 3 * 2 ^ (3 * r - 1 + 1) ∣ N := by
        rw [hrew]
        exact dvd_mul_of_dvd_left (mul_dvd_mul_left 3 (Nat.pow_dvd_pow 2 (by omega))) d
      have hc := card_filter_three_exact_pow2 (N := N) (j := 3 * r - 1) hN3
      rw [hrew] at hc
      rw [hc]
      simp only [N, R]
      have hpow : 3 * 2 ^ (4 * r) * d = (3 * 2 ^ (3 * r)) * (2 ^ r * d) := by
        have : 2 ^ (4 * r) = 2 ^ (3 * r) * 2 ^ r := by rw [← pow_add]; congr 1; omega
        rw [this]; ring
      rw [hpow, Nat.mul_div_cancel_left _ (by positivity)]
    have hL4 : L4.card = 6 * d := by
      have hN4 : 2 ^ (4 * r - 1) ∣ N :=
        dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (Nat.pow_dvd_pow 2 (by omega)) 3) d
      rw [card_filter_dvd_val (by positivity) hN4]
      simp only [N]
      have hpow : 3 * 2 ^ (4 * r) * d = 2 ^ (4 * r - 1) * (6 * d) := by
        have h1 : 2 ^ (4 * r) = 2 ^ (4 * r - 1) * 2 := by
          conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ 4 * r), pow_succ]
        rw [h1]; ring
      rw [hpow, Nat.mul_div_cancel_left _ (by positivity)]
    have hBle : B.card ≤ (R ^ 3 + R ^ 2 + R + 6) * d := by
      calc B.card
          ≤ (L1 ∪ L2 ∪ L3).card + L4.card := Finset.card_union_le _ _
        _ ≤ (L1 ∪ L2).card + L3.card + L4.card := by gcongr; exact Finset.card_union_le _ _
        _ ≤ L1.card + L2.card + L3.card + L4.card := by gcongr; exact Finset.card_union_le _ _
        _ = (R ^ 3 + R ^ 2 + R + 6) * d := by rw [hL1, hL2, hL3, hL4]; ring
    have hdle2R : d ≤ 2 * R := by
      have : 2 ^ m = 2 * R := by simp only [R, ← hrm, pow_succ']
      omega
    have hlt : B.card < 3 * R ^ 4 := by
      have hpoly : (R ^ 3 + R ^ 2 + R + 6) * (2 * R) < 3 * R ^ 4 := by
        nlinarith [sq_nonneg R]
      calc B.card ≤ (R ^ 3 + R ^ 2 + R + 6) * d := hBle
        _ ≤ (R ^ 3 + R ^ 2 + R + 6) * (2 * R) := Nat.mul_le_mul_left _ hdle2R
        _ < 3 * R ^ 4 := hpoly
    have hN_eq : N = 3 * R ^ 4 * d := by
      simp only [N, R, ← pow_mul]; ring_nf
    have hAcard : A.card + B.card = N := by
      have := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ B)
      simpa [A, ZMod.card] using this
    have hmul : d * B.card < N := by
      have h1 : d * B.card < 3 * R ^ 4 * d := by
        rw [mul_comm d B.card]; exact (Nat.mul_lt_mul_right hdpos).mpr hlt
      omega
    have hAeq : d * A.card + d * B.card = d * N := by rw [← mul_add, hAcard]
    have hdm1 : (d - 1) * N + N = d * N := by
      cases d with
      | zero => omega
      | succ d' => simp [Nat.succ_mul]
    omega

/-- **Theorem 3 (Complete Refutation of Meng's Conjecture 10 for EVERY `d ≥ 5`):**
For every integer `d ≥ 5`, there exists a positive integer `N` divisible by `d` and a
`{x, 2x, ..., (d-1)x}`-free subset `A ⊆ ZMod N` with `d * A.card > (d - 1) * N`. -/
theorem disproof_meng_conjecture_10_all_d_ge_5 {d : ℕ} (hd : 5 ≤ d) :
    ∃ (N : ℕ) (_ : NeZero N) (A : Finset (ZMod N)),
      d ∣ N ∧ IsMultipleFree d A ∧ d * A.card > (d - 1) * N := by
  let m := Nat.log 2 (d - 1) + 1
  have hm_lo : 2 ^ (m - 1) < d := by
    have h1 : 2 ^ Nat.log 2 (d - 1) ≤ d - 1 := Nat.pow_log_le_self 2 (by omega)
    have : m - 1 = Nat.log 2 (d - 1) := by omega
    rw [this]; omega
  have hm_hi : d ≤ 2 ^ m := by
    have h2 : d - 1 < 2 ^ (Nat.log 2 (d - 1) + 1) := Nat.lt_pow_succ_log_self (by decide) (d - 1)
    have : m = Nat.log 2 (d - 1) + 1 := rfl
    rw [this]; omega
  have hm3 : 3 ≤ m := by
    have : 2 ≤ Nat.log 2 (d - 1) :=
      (Nat.le_log_iff_pow_le (by decide) (by omega)).mpr (by omega)
    omega
  by_cases hcase : d + 2 ≤ 2 ^ m
  · exact refutation_case_A hm3 hm_lo hcase
  · exact refutation_case_B hm3 (by omega) hm_hi

/-- **Pullback Lifting Lemma:**
Pulling back a `{x, ..., (d-1)x}`-free subset `A ⊆ ZMod N` along the canonical projection
`ZMod (t * N) → ZMod N` preserves `{x, ..., (d-1)x}`-freeness and multiplies cardinality by `t`,
preserving the exact density `|A| / N`. -/
theorem pullback_multipleFree {N t d : ℕ} [NeZero N] [NeZero t]
    (A : Finset (ZMod N)) (hA : IsMultipleFree d A) :
    letI : NeZero (t * N) := ⟨mul_ne_zero (NeZero.ne t) (NeZero.ne N)⟩
    let π : ZMod (t * N) →+* ZMod N := ZMod.castHom (dvd_mul_left N t) (ZMod N)
    let At : Finset (ZMod (t * N)) := Finset.univ.filter (fun x => π x ∈ A)
    IsMultipleFree d At ∧ At.card = t * A.card := by
  have : NeZero (t * N) := ⟨mul_ne_zero (NeZero.ne t) (NeZero.ne N)⟩
  let π : ZMod (t * N) →+* ZMod N := ZMod.castHom (dvd_mul_left N t) (ZMod N)
  let At : Finset (ZMod (t * N)) := Finset.univ.filter (fun x => π x ∈ A)
  refine ⟨?_, ?_⟩
  · intro x
    rcases hA (π x) with ⟨k, hk1, hkd, hknot⟩
    refine ⟨k, hk1, hkd, ?_⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rwa [map_mul, map_natCast]
  · have hfib := Finset.card_eq_sum_card_fiberwise
      (s := At) (t := A) (f := π)
      (fun x hx => (Finset.mem_filter.mp hx).2)
    rw [hfib]
    have hfiber_card : ∀ y ∈ A, (At.filter (fun x => π x = y)).card = t := by
      intro y hy
      have hfilt : At.filter (fun x => π x = y) = Finset.univ.filter (fun x => π x = y) := by
        ext x
        simp only [At, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun h => h.2, fun h => ⟨h.symm ▸ hy, h⟩⟩
      rw [hfilt]
      have hNpos : 0 < N := NeZero.pos N
      refine Finset.card_eq_of_bijective
        (fun q _ => ((y.val + q * N : ℕ) : ZMod (t * N)))
        (fun x hx => ?_)
        (fun q _ => ?_)
        (fun q1 q2 hq1 hq2 h => ?_)
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
        have hmod : x.val % N = y.val := by
          have h1 : (x.val : ZMod N) = y := by
            have := hx
            rw [← ZMod.natCast_zmod_val x, map_natCast] at this
            exact this
          rw [← h1, ZMod.val_natCast]
        have hqlt : x.val / N < t :=
          Nat.div_lt_of_lt_mul (lt_of_lt_of_eq x.val_lt (mul_comm t N))
        refine ⟨x.val / N, hqlt, ?_⟩
        have hdecomp : y.val + x.val / N * N = x.val := by
          rw [← hmod, mul_comm (x.val / N) N]
          exact Nat.mod_add_div x.val N
        rw [hdecomp, ZMod.natCast_zmod_val]
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rw [map_natCast]
        push_cast
        rw [ZMod.natCast_zmod_val, ZMod.natCast_self, mul_zero, add_zero]
      · have hlt1 : y.val + q1 * N < t * N := by
          have : q1 * N + N ≤ t * N := by
            have : (q1 + 1) * N ≤ t * N := Nat.mul_le_mul_right N hq1
            linarith
          have := y.val_lt
          omega
        have hlt2 : y.val + q2 * N < t * N := by
          have : q2 * N + N ≤ t * N := by
            have : (q2 + 1) * N ≤ t * N := Nat.mul_le_mul_right N hq2
            linarith
          have := y.val_lt
          omega
        have hval := congrArg ZMod.val h
        rw [ZMod.val_natCast_of_lt hlt1, ZMod.val_natCast_of_lt hlt2] at hval
        have hmul_eq : q1 * N = q2 * N := by omega
        exact Nat.mul_right_cancel hNpos hmul_eq
    rw [Finset.sum_congr rfl hfiber_card, Finset.sum_const, smul_eq_mul, mul_comm]

/-- **Corollary (Infinitely Many Counterexamples with Linear Excess for Every `d ≥ 5`):**
For every integer `d ≥ 5` and every `t ≥ 1`, there exists `N ≥ t` divisible by `d` and a
`{x, 2x, ..., (d-1)x}`-free subset `A ⊆ ZMod N` with `d * A.card ≥ (d - 1) * N + t`. -/
theorem disproof_meng_conjecture_10_infinite_family {d t : ℕ} (hd : 5 ≤ d) (ht : 1 ≤ t) :
    ∃ (N : ℕ) (_ : NeZero N) (A : Finset (ZMod N)),
      t ≤ N ∧ d ∣ N ∧ IsMultipleFree d A ∧ d * A.card ≥ (d - 1) * N + t := by
  rcases disproof_meng_conjecture_10_all_d_ge_5 hd with ⟨N0, hN0, A0, hdN0, hfree0, hgt0⟩
  have : NeZero t := ⟨by omega⟩
  have : NeZero (t * N0) := ⟨mul_ne_zero (NeZero.ne t) (NeZero.ne N0)⟩
  rcases pullback_multipleFree (N := N0) (t := t) A0 hfree0 with ⟨hfree, hcard⟩
  refine ⟨t * N0, inferInstance,
    Finset.univ.filter (fun x : ZMod (t * N0) => ZMod.castHom (dvd_mul_left N0 t) (ZMod N0) x ∈ A0),
    ?_, dvd_mul_of_dvd_right hdN0 t, hfree, ?_⟩
  · have hN0pos : 1 ≤ N0 := NeZero.pos N0
    nlinarith
  · rw [hcard]
    have h1 : (d - 1) * N0 + 1 ≤ d * A0.card := hgt0
    have h2 : t * ((d - 1) * N0 + 1) ≤ t * (d * A0.card) := Nat.mul_le_mul_left t h1
    linarith

/-! ## Part 4: Unified Sharp Dichotomy for Meng's Conjecture 10 (`d ≤ 4` vs `d ≥ 5`) -/

/-- Trivial base case `d = 2`: a `{x}`-free subset of `ZMod N` is empty. -/
theorem card_le_one_half_of_multipleFree_two {N : ℕ} [NeZero N]
    (A : Finset (ZMod N)) (hA : IsMultipleFree 2 A) :
    2 * A.card ≤ 1 * N := by
  have hempty : A = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro x hx
    rcases hA x with ⟨k, hk1, hk2, hknot⟩
    have hk : k = 1 := by omega
    subst hk
    simp only [Nat.cast_one, one_mul] at hknot
    exact hknot hx
  simp [hempty]

/-- Known case `d = 3` (Meng 2026): every `{x, 2x}`-free subset of `ZMod N` satisfies
`3 * A.card ≤ 2 * N` (even without `3 ∣ N`). -/
theorem card_le_two_thirds_of_multipleFree_three {N : ℕ} [NeZero N]
    (A : Finset (ZMod N)) (hA : IsMultipleFree 3 A) :
    3 * A.card ≤ 2 * N := by
  let B : Finset (ZMod N) := Finset.univ \ A
  have hAB : A.card + B.card = N := by
    have := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ A)
    simpa [B, ZMod.card, add_comm] using this
  have hcover : ∀ x : ZMod N,
      (1 : ℕ) ≤ (if x ∈ B then 1 else 0) + (if (2 : ZMod N) * x ∈ B then 1 else 0) := by
    intro x
    rcases hA x with ⟨k, hk1, hk3, hknot⟩
    have hmemB : ((k : ZMod N) * x) ∈ B := by simp [B, hknot]
    have hk_cases : k = 1 ∨ k = 2 := by omega
    rcases hk_cases with rfl | rfl
    · simp only [Nat.cast_one, one_mul] at hmemB
      simp only [hmemB, ↓reduceIte]; omega
    · simp only [Nat.cast_ofNat] at hmemB
      simp only [hmemB, ↓reduceIte]; omega
  have hsum_le : N ≤ (∑ x : ZMod N, if x ∈ B then (1 : ℕ) else 0) +
      (∑ x : ZMod N, if (2 : ZMod N) * x ∈ B then (1 : ℕ) else 0) := by
    calc N = ∑ _x : ZMod N, (1 : ℕ) := by simp [ZMod.card]
      _ ≤ ∑ x : ZMod N, ((if x ∈ B then (1 : ℕ) else 0) +
            (if (2 : ZMod N) * x ∈ B then (1 : ℕ) else 0)) :=
          Finset.sum_le_sum (fun x _ => hcover x)
      _ = _ := by simp only [Finset.sum_add_distrib]
  have hS1 : (∑ x : ZMod N, if x ∈ B then (1 : ℕ) else 0) = B.card := by
    rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
    congr 1; ext x; simp
  have hS2 : (∑ x : ZMod N, if (2 : ZMod N) * x ∈ B then (1 : ℕ) else 0) ≤ 2 * B.card := by
    rw [← Finset.sum_filter]
    have hfib := Finset.sum_fiberwise_of_maps_to
      (s := Finset.univ.filter (fun x : ZMod N => (2 : ZMod N) * x ∈ B))
      (t := B) (g := fun x : ZMod N => (2 : ZMod N) * x)
      (f := fun _ : ZMod N => (1 : ℕ))
      (fun x hx => (Finset.mem_filter.mp hx).2)
    rw [← hfib]
    calc (∑ y ∈ B, ∑ _x ∈ (Finset.univ.filter (fun x : ZMod N => (2 : ZMod N) * x ∈ B)).filter
            (fun x : ZMod N => (2 : ZMod N) * x = y), (1 : ℕ))
        = ∑ y ∈ B, (Finset.univ.filter (fun x : ZMod N => (2 : ZMod N) * x = y)).card := by
          refine Finset.sum_congr rfl (fun y hy => ?_)
          rw [Finset.sum_const, smul_eq_mul, mul_one]
          congr 1; ext x
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨fun h => h.2, fun h => ⟨h.symm ▸ hy, h⟩⟩
      _ ≤ ∑ _y ∈ B, 2 := Finset.sum_le_sum (fun y _ => by
          simpa using card_filter_mul_eq_le (N := N) (c := 2) (by decide) y)
      _ = 2 * B.card := by simp [Finset.sum_const, mul_comm]
  omega

/-- **Main Theorem (Complete Dichotomy for Meng's Conjecture 10):**
For every integer `d ≥ 2`, Meng's Conjecture 10 — that every `{x, 2x, ..., (d-1)x}`-free
subset `A ⊆ ZMod N` with `d ∣ N` satisfies `d * |A| ≤ (d - 1) * N` — holds if and only if
`d ≤ 4`. -/
theorem meng_conjecture_10_complete_resolution {d : ℕ} (hd : 2 ≤ d) :
    (∀ (N : ℕ) [NeZero N], d ∣ N → ∀ A : Finset (ZMod N),
      IsMultipleFree d A → d * A.card ≤ (d - 1) * N) ↔ d ≤ 4 := by
  constructor
  · intro hconj
    by_contra hgt
    have hd5 : 5 ≤ d := by omega
    rcases disproof_meng_conjecture_10_all_d_ge_5 hd5 with ⟨N, hN, A, hdN, hfree, hviol⟩
    have hle := hconj N hdN A hfree
    omega
  · intro hd4 N _ _ A hfree
    have hcases : d = 2 ∨ d = 3 ∨ d = 4 := by omega
    rcases hcases with rfl | rfl | rfl
    · exact card_le_one_half_of_multipleFree_two A hfree
    · exact card_le_two_thirds_of_multipleFree_three A hfree
    · exact card_le_three_fourths_of_multipleFree_four A hfree

end MengCubeFree

#print axioms MengCubeFree.card_le_three_fourths_of_multipleFree_four
#print axioms MengCubeFree.card_le_three_fourths_of_cubeFree_four
#print axioms MengCubeFree.counterexample40_spec
#print axioms MengCubeFree.disproof_meng_conjecture_10_all_d_ge_5
#print axioms MengCubeFree.disproof_meng_conjecture_10_infinite_family
#print axioms MengCubeFree.meng_conjecture_10_complete_resolution

