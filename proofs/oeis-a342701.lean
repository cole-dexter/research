import OMAStatements.S_oeis_a342701

/-!
Under Dickson's conjecture, for even n take primes t and 2t-1 with t > 2n (the forms t and 2t-1 are
admissible: their product is 1 at t = 1). Then k = n(2t-1) satisfies phi(n+k) = phi(2nt) =
2 phi(n)(t-1) = phi(n)(2t-2) = phi(k). Two such t give two solutions k.
-/

namespace OMA.S_oeis_a342701.Aux

open OMA.S_oeis_a342701

theorem key (n t : ℕ) (hn : 0 < n) (he : Even n) (ht : t.Prime) (ht2 : (2 * t - 1).Prime)
    (hlt : 2 * n < t) : Nat.totient (n + n * (2 * t - 1)) = Nat.totient (n * (2 * t - 1)) := by
  have h1 : n + n * (2 * t - 1) = (2 * n) * t := by
    obtain ⟨s, rfl⟩ : ∃ s, t = s + 1 := ⟨t - 1, by have := ht.one_lt; omega⟩
    rw [show 2 * (s + 1) - 1 = 2 * s + 1 by omega]; ring
  have hcop1 : Nat.Coprime (2 * n) t := by
    apply Nat.Coprime.symm
    apply (Nat.Prime.coprime_iff_not_dvd ht).mpr
    intro hd; have := Nat.le_of_dvd (by omega) hd; omega
  have hcop2 : Nat.Coprime n (2 * t - 1) := by
    apply Nat.Coprime.symm
    apply (Nat.Prime.coprime_iff_not_dvd ht2).mpr
    intro hd; have := Nat.le_of_dvd hn hd; omega
  rw [h1, Nat.totient_mul hcop1, Nat.totient_mul hcop2, Nat.totient_prime ht, Nat.totient_prime ht2,
    Nat.totient_mul_of_prime_of_dvd Nat.prime_two (even_iff_two_dvd.mp he)]
  have : 1 ≤ t := ht.one_lt.le
  rw [show 2 * t - 1 - 1 = 2 * (t - 1) by omega]; ring

theorem main' : Dickson →
      ∀ n : ℕ, 0 < n → Even n →
        ∃ k₁ k₂ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧
          Nat.totient (n + k₁) = Nat.totient k₁ ∧ Nat.totient (n + k₂) = Nat.totient k₂ := by
  intro hD n hn he
  have hS := hD 2 ![1, 2] ![0, -1] (by intro i; fin_cases i <;> simp) (by
    intro p hp
    refine ⟨1, ?_⟩
    simp [Fin.prod_univ_two]
    intro h
    have := Int.eq_one_of_dvd_one (by positivity) h
    exact hp.one_lt.ne' (by exact_mod_cast this))
  obtain ⟨t1, ht1, hlt1⟩ := hS.exists_gt (2 * n)
  obtain ⟨t2, ht2, hlt2⟩ := hS.exists_gt t1
  have pr : ∀ t ∈ {n : ℕ | ∀ i, 0 < (![1, 2] : Fin 2 → ℤ) i * n + (![0, -1] : Fin 2 → ℤ) i ∧
      ((![1, 2] : Fin 2 → ℤ) i * n + (![0, -1] : Fin 2 → ℤ) i).natAbs.Prime},
      t.Prime ∧ (2 * t - 1).Prime := by
    intro t ht
    have h0 := ht 0
    have h1 := ht 1
    simp at h0 h1
    refine ⟨by simpa using h0.2, ?_⟩
    have : ((2 : ℤ) * t + -1).natAbs = 2 * t - 1 := by omega
    rw [this] at h1; exact h1.2
  obtain ⟨p1, q1⟩ := pr t1 ht1
  obtain ⟨p2, q2⟩ := pr t2 ht2
  refine ⟨n * (2 * t1 - 1), n * (2 * t2 - 1), ?_, ?_, key n t1 hn he p1 q1 hlt1,
    key n t2 hn he p2 q2 (by omega)⟩
  · have := p1.one_lt; exact Nat.mul_pos hn (by omega)
  · have := p1.one_lt
    apply Nat.mul_lt_mul_of_pos_left _ hn; omega

end OMA.S_oeis_a342701.Aux

open OMA.S_oeis_a342701 in
theorem OMA.solution : type_of% @OMA.S_oeis_a342701.main := OMA.S_oeis_a342701.Aux.main'
