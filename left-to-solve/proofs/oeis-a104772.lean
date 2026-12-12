import OMAStatements.S_oeis_a104772

open OMA.S_oeis_a104772

namespace GoldbachCode

lemma product (p q : ℕ) (hp : p.Prime) (hq : q.Prime) (he : Even (p + q)) :
    A104774 (p * q) = p + q := by
  have hp2 := hp.two_le
  have hq2 := hq.two_le
  have h4 : 4 ≤ p * q := by nlinarith
  have hfac : (p * q).minFac.Prime := Nat.minFac_prime (by omega)
  have hm : (p * q).minFac = p ∨ (p * q).minFac = q := by
    rcases hfac.dvd_mul.mp (Nat.minFac_dvd _) with h | h
    · exact .inl ((hp.dvd_iff_eq hfac.ne_one).mp h).symm
    · exact .inr ((hq.dvd_iff_eq hfac.ne_one).mp h).symm
  rw [A104774]
  rcases hp.eq_two_or_odd with rfl | hpodd
  · have : q = 2 := by
      rw [Nat.even_iff] at he
      rcases hq.eq_two_or_odd with h | h <;> omega
    subst q
    norm_num
  rcases hq.eq_two_or_odd with rfl | hqodd
  · rw [Nat.even_iff] at he
    omega
  have hodd : ¬ 2 ∣ p * q := by
    rintro h
    rcases Nat.prime_two.dvd_mul.mp h with h | h <;> omega
  rw [if_neg (show ¬ p * q ≤ 4 by omega), if_neg hodd]
  rcases hm with h | h
  · rw [h, Nat.mul_div_cancel_left _ hp.pos, if_pos hq]
  · rw [h, Nat.mul_div_cancel _ hq.pos, if_pos hp, add_comm]

lemma correct (n m : ℕ) (h : Encodes n m) : A104774 m = n := by
  obtain ⟨hn, h⟩ := h
  split at h
  · subst m
    rw [A104774, if_pos (by omega), if_neg (by omega)]
  obtain ⟨p, q, hp, hq, he, rfl⟩ := h
  have hd := product p q hp hq (by rw [Nat.even_iff]; omega)
  rcases Nat.mod_two_eq_zero_or_one n with h0 | h1
  · simpa [h0, he] using hd
  · have hp2 := hp.two_le
    have hq2 := hq.two_le
    rw [h1, show 1 + 1 = 2 by rfl, A104774,
      if_neg (show ¬ 2 * (p * q) ≤ 4 by nlinarith),
      if_pos (dvd_mul_right 2 _), Nat.mul_div_cancel_left _ (by decide : 0 < 2), hd]
    omega

lemma total : (∀ n : ℕ, 0 < n → ∃ m : ℕ, Encodes n m) ↔ Goldbach := by
  constructor
  · intro h n hn he
    obtain ⟨m, _, hm⟩ := h n (by omega)
    rw [if_neg (by omega : ¬ n ≤ 2)] at hm
    obtain ⟨p, q, hp, hq, hsum, _⟩ := hm
    exact ⟨p, q, hp, hq, by simpa [Nat.even_iff.mp he] using hsum⟩
  · intro h n hn
    by_cases h2 : n ≤ 2
    · exact ⟨n, hn, by simp [h2]⟩
    obtain ⟨p, q, hp, hq, he⟩ := h (n + n % 2) (by omega) (by rw [Nat.even_iff]; omega)
    exact ⟨_, hn, by rw [if_neg h2]; exact ⟨p, q, hp, hq, he, rfl⟩⟩

end GoldbachCode

open GoldbachCode in
theorem OMA.solution : type_of% @OMA.S_oeis_a104772.main := by
  refine ⟨correct, total, ?_⟩
  intro h n hn
  classical
  have hx := total.mpr h n hn
  unfold A104772
  rw [dif_pos hx, Option.map_some, correct _ _ (Nat.find_spec hx)]
