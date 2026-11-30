import OMAStatements.S_oeis_a396324

namespace A396324Proof
open OMA.S_oeis_a396324

lemma rad_dvd (k : ℕ) : rad k ∣ k := Nat.prod_primeFactors_dvd k

lemma rad_pos (k : ℕ) : 0 < rad k :=
  Finset.prod_pos (fun p hp => (Nat.prime_of_mem_primeFactors hp).pos)

lemma dvd_rad_of_prime {q k : ℕ} (hq : q.Prime) (hk : k ≠ 0) (h : q ∣ k) : q ∣ rad k :=
  Finset.dvd_prod_of_mem _ (Nat.mem_primeFactors.2 ⟨hq, h, hk⟩)

lemma prod_sq_dvd (n : ℕ) : ∀ s : Finset ℕ, (∀ p ∈ s, p.Prime) → (∀ p ∈ s, p ^ 2 ∣ n) →
    ∏ p ∈ s, p ^ 2 ∣ n := by
  intro s
  induction s using Finset.induction_on with
  | empty => intro _ _; simp
  | insert a s ha ih =>
    intro hp hd
    rw [Finset.prod_insert ha]
    apply Nat.Coprime.mul_dvd_of_dvd_of_dvd
    · apply Nat.Coprime.prod_right
      intro q hq
      apply Nat.Coprime.pow
      apply (Nat.coprime_primes (hp a (Finset.mem_insert_self a s))
        (hp q (Finset.mem_insert_of_mem hq))).2
      rintro rfl; exact ha hq
    · exact hd a (Finset.mem_insert_self a s)
    · exact ih (fun q hq => hp q (Finset.mem_insert_of_mem hq))
        (fun q hq => hd q (Finset.mem_insert_of_mem hq))

lemma rad_sq_dvd {k : ℕ} (hk : IsPowerful k) : rad k ^ 2 ∣ k := by
  unfold rad
  rw [← Finset.prod_pow]
  exact prod_sq_dvd k _ (fun p hp => Nat.prime_of_mem_primeFactors hp)
    (fun p hp => hk.2 p (Nat.prime_of_mem_primeFactors hp) (Nat.dvd_of_mem_primeFactors hp))

lemma two_le_rad {k : ℕ} (hk : 1 < k) : 2 ≤ rad k := by
  obtain ⟨p, hp, hpk⟩ := Nat.exists_prime_and_dvd (show k ≠ 1 by omega)
  have h1 := dvd_rad_of_prime hp (by omega) hpk
  have h2 := Nat.le_of_dvd (rad_pos k) h1
  have := hp.two_le
  omega

lemma powerful_mem {k : ℕ} (hk : IsPowerful k) (h4 : 4 < k) : IsA396324 k := by
  have hR2 : 2 ≤ rad k := two_le_rad (by omega)
  have hRk : rad k ∣ k := rad_dvd k
  have hsq := rad_sq_dvd hk
  have hpr : ∀ q : ℕ, q.Prime → q ∣ k → q ∣ rad k := fun q hq h => dvd_rad_of_prime hq (by omega) h
  unfold IsA396324
  generalize rad k = R at hR2 hRk hsq hpr ⊢
  obtain ⟨t, ht⟩ := hsq
  have ht1 : 1 ≤ t := by
    rcases Nat.eq_zero_or_pos t with h | h
    · rw [h] at ht; omega
    · exact h
  obtain ⟨c, hc2, hcop, hck⟩ : ∃ c : ℕ, 2 ≤ c ∧ Nat.Coprime c R ∧ R * c < k := by
    by_cases hR2' : R = 2
    · subst hR2'
      refine ⟨3, by norm_num, by decide, ?_⟩
      have : 2 ≤ t := by
        by_contra hcon
        have : t = 1 := by omega
        rw [this] at ht; omega
      rw [ht]; nlinarith
    · refine ⟨R - 1, by omega, ?_, ?_⟩
      · have e : R = (R - 1) + 1 := by omega
        conv_rhs => rw [e]
        simp
      · have : R * (R - 1) < R * R := Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
        rw [ht]; nlinarith
  refine ⟨R * c, hck, fun m => ⟨?_, ?_⟩⟩
  · exact Nat.dvd_gcd (Dvd.dvd.add (dvd_mul_right R c) (Dvd.dvd.mul_left hRk m)) hRk
  · intro hdiv
    have hs : R * c + m * k = R * (c + R * (m * t)) := by rw [ht]; ring
    have hu : Nat.Coprime (c + R * (m * t)) R := by
      rw [Nat.coprime_add_mul_left_left]; exact hcop
    obtain ⟨q, hq, hqu⟩ := Nat.exists_prime_and_dvd (show c + R * (m * t) ≠ 1 by
      have := Nat.zero_le (R * (m * t)); omega)
    have hqs : q ∣ R * c + m * k := by rw [hs]; exact Dvd.dvd.mul_left hqu R
    have hs0 : R * c + m * k ≠ 0 := by
      have : 0 < R * c := Nat.mul_pos (by omega) (by omega)
      omega
    have hqk : q ∣ k := (dvd_rad_of_prime hq hs0 hqs).trans hdiv
    have hqR : q ∣ R := hpr q hq hqk
    have := Nat.eq_one_of_dvd_coprimes hu hqu hqR
    exact hq.one_lt.ne' this

end A396324Proof

namespace A396324Proof
open OMA.S_oeis_a396324

lemma powerful_eight : IsPowerful 8 := by
  refine ⟨by norm_num, fun p hp hd => ?_⟩
  have : p ∣ 2 ^ 3 := by norm_num; exact hd
  have h2 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 (hp.dvd_of_dvd_pow this)
  subst h2; norm_num

lemma subset_powerful {k : ℕ} (h : IsA359280 k) : IsPowerful k ∧ 4 < k := by
  obtain ⟨hp, hpp, _⟩ := h
  refine ⟨hp, ?_⟩
  by_contra hcon
  have h0 := hp.1
  interval_cases k
  · exact hpp (Or.inl rfl)
  · have := hp.2 2 Nat.prime_two (dvd_refl 2); norm_num at this
  · have := hp.2 3 Nat.prime_three (dvd_refl 3); norm_num at this
  · exact hpp (Or.inr ⟨2, 2, Nat.prime_two.prime, by norm_num, by norm_num⟩)

end A396324Proof

open OMA.S_oeis_a396324 in
theorem OMA.solution : type_of% @OMA.S_oeis_a396324.main := by
  refine ⟨⟨fun k hk => ?_, fun hsub => ?_⟩, fun k hk h4 => A396324Proof.powerful_mem hk h4⟩
  · obtain ⟨h1, h2⟩ := A396324Proof.subset_powerful hk
    exact A396324Proof.powerful_mem h1 h2
  · have h8 : (8 : ℕ) ∈ {k | IsA396324 k} :=
      A396324Proof.powerful_mem A396324Proof.powerful_eight (by norm_num)
    have := (hsub h8).2.1
    exact this (Or.inr ⟨2, 3, Nat.prime_two.prime, by norm_num, by norm_num⟩)

-- The statement statements/oeis-a396324.lean is now merged upstream; this proof was re-checked against it (tools/check.sh: accepted).

-- Re-checked against the proof now on main (tools/prooflen.py: shorter, 3503 against 4209).
