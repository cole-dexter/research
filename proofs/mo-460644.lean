import OMAStatements.S_mo_460644

namespace MO460644Aux
open OMA.S_mo_460644

lemma a_cons (n b : ℕ) (hn : 0 < n) (hd : Nat.digits 2 (2 * n + b) = b :: Nat.digits 2 n) :
    a (2 * n + b) = b * (n % 2) + a n := by
  unfold a
  rw [hd]
  rw [Nat.digits_def' (by norm_num) hn]
  simp

lemma digits_even (n : ℕ) (hn : 0 < n) : Nat.digits 2 (2 * n + 0) = 0 :: Nat.digits 2 n := by
  rw [Nat.digits_def' (by norm_num) (by omega)]
  congr 2 <;> omega

lemma digits_odd (n : ℕ) : Nat.digits 2 (2 * n + 1) = 1 :: Nat.digits 2 n := by
  rw [Nat.digits_def' (by norm_num) (by omega)]
  congr 2 <;> omega

end MO460644Aux

open OMA.S_mo_460644 in
theorem OMA.solution : type_of% @OMA.S_mo_460644.main := by
  intro n
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine ⟨rfl, ?_⟩
    simp [WS, a]
  constructor
  · unfold WS
    have h := MO460644Aux.a_cons n 0 hn (MO460644Aux.digits_even n hn)
    simp only [add_zero, zero_mul, zero_add] at h
    rw [h]
  · unfold WS
    rw [MO460644Aux.a_cons n 1 hn (MO460644Aux.digits_odd n), pow_add, one_mul]
    congr 1
    rcases Nat.even_or_odd n with ⟨k, hk⟩ | ⟨k, hk⟩
    · subst hk
      rw [show (k + k) % 2 = 0 by omega, show k + k = 2 * k by ring, pow_mul]
      simp
    · subst hk
      rw [show (2 * k + 1) % 2 = 1 by omega, pow_succ, pow_succ, pow_mul]
      simp
