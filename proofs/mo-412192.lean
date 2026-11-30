import OMAStatements.S_mo_412192

open OMA.S_mo_412192 in
theorem OMA.solution : type_of% @OMA.S_mo_412192.main := by
  refine ⟨by norm_num, ?_⟩
  intro p hp
  constructor
  · intro h
    have h' : p ∣ 2 ^ 4 * 3 ^ 4 * 5 ^ 3 := by norm_num; exact h
    rcases (Nat.Prime.dvd_mul hp).mp h' with h1 | h5
    · rcases (Nat.Prime.dvd_mul hp).mp h1 with h2 | h3
      · left; exact (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow h2)
      · right; left; exact (Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp (hp.dvd_of_dvd_pow h3)
    · right; right; exact (Nat.prime_dvd_prime_iff_eq hp Nat.prime_five).mp (hp.dvd_of_dvd_pow h5)
  · rintro (rfl | rfl | rfl) <;> norm_num
