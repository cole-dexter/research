import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R3

-- Step Erdos1052.erdos_1052.R1.H2.R3.H1: hypothesis H1 of reduction Erdos1052.erdos_1052.R1.H2.R3
-- Credit: @cole-dexter
-- Subbarao-Warren fixed-rank finiteness: a unitary perfect number is bounded in terms of the
-- number of its odd prime factors. The set T of unitary prime-power components of n has
-- prod (1 + 1/q) = 2 and card = (number of odd primes) + 1; the merged ancestor lemma
-- finite_finsets_prod_one_add_inv says there are finitely many such T, and n = prod T.

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R3.H1 := by
  classical
  refine ⟨fun k => ((OMA.R_Erdos1052_erdos_1052_R1.finite_finsets_prod_one_add_inv
    (k + 1) 2).toFinset).sup (fun T => ∏ q ∈ T, q), ?_⟩
  intro n h ha
  have hn0 : n ≠ 0 := h.2.ne'
  have hinj : Set.InjOn (fun p => p ^ n.factorization p) (n.primeFactors : Set ℕ) := by
    intro p hp q hq hpq
    have hpp := Nat.prime_of_mem_primeFactors hp
    have hqp := Nat.prime_of_mem_primeFactors hq
    have hpos : 0 < n.factorization p :=
      hpp.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hp)
    have hd : p ∣ q ^ n.factorization q := by
      have hpq' : p ^ n.factorization p = q ^ n.factorization q := hpq
      rw [← hpq']
      exact dvd_pow_self p hpos.ne'
    exact (Nat.prime_dvd_prime_iff_eq hpp hqp).mp (hpp.dvd_of_dvd_pow hd)
  have h2dvd : 2 ∣ n :=
    (pow_dvd_pow 2 ha).trans (pow_padicValNat_dvd (p := 2) (n := n))
  have h2mem : 2 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h2dvd, hn0⟩
  have hcard : (n.primeFactors.image (fun p => p ^ n.factorization p)).card =
      (n.primeFactors.erase 2).card + 1 := by
    rw [Finset.card_image_of_injOn hinj, Finset.card_erase_add_one h2mem]
  have hprodT : ∏ q ∈ n.primeFactors.image (fun p => p ^ n.factorization p), q = n := by
    rw [Finset.prod_image hinj]
    exact OMA.R_Erdos1052_erdos_1052_R1.prod_primeFactors_pow_self hn0
  have hval : ∏ q ∈ n.primeFactors.image (fun p => p ^ n.factorization p),
      (1 + (q : ℝ)⁻¹) = 2 := by
    rw [Finset.prod_image hinj]
    have hb := OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul h
    have hs := OMA.R_Erdos1052_erdos_1052_R1.prod_primeFactors_pow_self hn0
    have hterm : ∀ p ∈ n.primeFactors, (1 + (((p ^ n.factorization p : ℕ)) : ℝ)⁻¹) =
        ((1 + p ^ n.factorization p : ℕ) : ℝ) / ((p ^ n.factorization p : ℕ) : ℝ) := by
      intro p hp
      have hp0 : 0 < p := (Nat.prime_of_mem_primeFactors hp).pos
      have hne : ((p ^ n.factorization p : ℕ) : ℝ) ≠ 0 := by
        have : 0 < p ^ n.factorization p := pow_pos hp0 _
        exact_mod_cast this.ne'
      rw [eq_div_iff hne, add_mul, inv_mul_cancel₀ hne]
      push_cast
      ring
    rw [Finset.prod_congr rfl hterm, Finset.prod_div_distrib, ← Nat.cast_prod, ← Nat.cast_prod,
      hb, hs]
    have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast hn0
    rw [div_eq_iff hnR]
    push_cast
    ring
  have hmem : n.primeFactors.image (fun p => p ^ n.factorization p) ∈
      (OMA.R_Erdos1052_erdos_1052_R1.finite_finsets_prod_one_add_inv
        ((n.primeFactors.erase 2).card + 1) 2).toFinset := by
    rw [Set.Finite.mem_toFinset]
    refine ⟨hcard, ?_, hval⟩
    intro q hq
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
    exact pow_pos (Nat.prime_of_mem_primeFactors hp).pos _
  have hle := Finset.le_sup (f := fun T : Finset ℕ => ∏ q ∈ T, q) hmem
  rw [hprodT] at hle
  exact hle
