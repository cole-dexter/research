import OMAStatements.S_oeis_a378738

namespace OMA.P_oeis_a378738

open OMA.S_oeis_a378738

theorem sigma_mul_le (a b : ℕ) :
    ArithmeticFunction.sigma 1 (a * b) ≤ ArithmeticFunction.sigma 1 a * ArithmeticFunction.sigma 1 b := by
  rw [ArithmeticFunction.sigma_one_apply, ArithmeticFunction.sigma_one_apply,
    ArithmeticFunction.sigma_one_apply, Nat.divisors_mul, Finset.mul_def, Finset.sum_mul_sum,
    ← Finset.sum_product']
  exact Finset.sum_image_le_of_nonneg (fun _ _ => Nat.zero_le _)

theorem sigma_prime (p : ℕ) (hp : p.Prime) : ArithmeticFunction.sigma 1 p = p + 1 := by
  have := ArithmeticFunction.sigma_one_apply_prime_pow (i := 1) hp
  simp [Finset.sum_range_succ] at this
  omega

theorem sigma_list_le (L : List ℕ) (h : ∀ p ∈ L, p.Prime) :
    ArithmeticFunction.sigma 1 L.prod ≤ (L.map (· + 1)).prod := by
  induction L with
  | nil => simp
  | cons p L ih =>
    simp only [List.prod_cons, List.map_cons]
    calc ArithmeticFunction.sigma 1 (p * L.prod)
        ≤ ArithmeticFunction.sigma 1 p * ArithmeticFunction.sigma 1 L.prod := sigma_mul_le _ _
      _ ≤ (p + 1) * (L.map (· + 1)).prod := by
        rw [sigma_prime p (h p (by simp))]
        exact Nat.mul_le_mul_left _ (ih (fun q hq => h q (by simp [hq])))

theorem nextPrime_spec (p : ℕ) : (nextPrime p).Prime ∧ p < nextPrime p := by
  have hne : {q : ℕ | q.Prime ∧ p < q}.Nonempty := by
    obtain ⟨q, hq1, hq2⟩ := Nat.exists_infinite_primes (p + 1)
    exact ⟨q, hq2, by omega⟩
  exact Nat.sInf_mem hne

theorem nextPrime_le (p q : ℕ) (hq : q.Prime) (hpq : p < q) : nextPrime p ≤ q :=
  Nat.sInf_le ⟨hq, hpq⟩

theorem nextPrime_odd (p : ℕ) (hp : p.Prime) (h2 : p ≠ 2) : p + 2 ≤ nextPrime p := by
  obtain ⟨h1, h2'⟩ := nextPrime_spec p
  by_contra hc
  have he : nextPrime p = p + 1 := by omega
  have hodd : Odd p := hp.odd_of_ne_two h2
  rw [he] at h1
  have : Even (p + 1) := hodd.add_one
  have := h1.even_iff.1 this
  have := hp.two_le
  omega

theorem shift_mul (a b : ℕ) (ha : a ≠ 0) (hb : b ≠ 0) :
    primeShift (a * b) = primeShift a * primeShift b := by
  unfold primeShift
  rw [Nat.factorization_mul ha hb]
  exact Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)

theorem shift_prime (p : ℕ) (hp : p.Prime) : primeShift p = nextPrime p := by
  unfold primeShift
  simp [hp.factorization]

theorem shift_one : primeShift 1 = 1 := by simp [primeShift]

theorem shift_list (L : List ℕ) (h : ∀ p ∈ L, p.Prime) :
    primeShift L.prod = (L.map nextPrime).prod := by
  induction L with
  | nil => simp [shift_one]
  | cons p L ih =>
    have hp := h p (by simp)
    have hL : L.prod ≠ 0 := by
      rw [Ne, List.prod_eq_zero_iff]
      intro h0; exact Nat.not_prime_zero (h 0 (by simp [h0]))
    simp only [List.prod_cons, List.map_cons]
    rw [shift_mul _ _ hp.ne_zero hL, shift_prime p hp, ih (fun q hq => h q (by simp [hq]))]

theorem shift_eq (n : ℕ) (hn : n ≠ 0) :
    primeShift n = (n.primeFactorsList.map nextPrime).prod := by
  conv_lhs => rw [← Nat.prod_primeFactorsList hn]
  exact shift_list _ (fun p hp => Nat.prime_of_mem_primeFactorsList hp)

theorem listle (L : List ℕ) (f g : ℕ → ℕ) (h : ∀ x ∈ L, f x ≤ g x) :
    (L.map f).prod ≤ (L.map g).prod := by
  induction L with
  | nil => simp
  | cons a L ih =>
    simp only [List.map_cons, List.prod_cons]
    exact Nat.mul_le_mul (h a (by simp)) (ih (fun x hx => h x (by simp [hx])))

theorem shift_ge (n : ℕ) (hn : n ≠ 0) : n ≤ primeShift n := by
  rw [shift_eq n hn]
  have h := listle n.primeFactorsList id nextPrime
    (fun x _ => le_of_lt (nextPrime_spec x).2)
  rw [List.map_id, Nat.prod_primeFactorsList hn] at h
  exact h

theorem poly_ineq (p : ℕ) (hp : 3 ≤ p) : (p + 1) ^ 7 ≤ (p + 2) ^ 4 * p ^ 3 := by
  obtain ⟨t, rfl⟩ : ∃ t, p = t + 3 := ⟨p - 3, by omega⟩
  have : (t + 3 + 2) ^ 4 * (t + 3) ^ 3 = (t + 3 + 1) ^ 7 +
      (t ^ 6 + 21 * t ^ 5 + 177 * t ^ 4 + 755 * t ^ 3 + 1671 * t ^ 2 + 1703 * t + 491) := by
    ring
  rw [this]
  exact Nat.le_add_right _ _

theorem key_odd (L : List ℕ) (h : ∀ p ∈ L, p.Prime ∧ p ≠ 2) :
    ((L.map (· + 1)).prod) ^ 7 ≤ ((L.map nextPrime).prod) ^ 4 * L.prod ^ 3 := by
  induction L with
  | nil => simp
  | cons p L ih =>
    obtain ⟨hpp, hp2⟩ := h p (by simp)
    have ih' := ih (fun x hx => h x (by simp [hx]))
    have h3 : 3 ≤ p := by
      have := hpp.two_le
      omega
    have hp : (p + 1) ^ 7 ≤ nextPrime p ^ 4 * p ^ 3 :=
      calc (p + 1) ^ 7 ≤ (p + 2) ^ 4 * p ^ 3 := poly_ineq p h3
        _ ≤ nextPrime p ^ 4 * p ^ 3 := by
          apply Nat.mul_le_mul_right
          exact Nat.pow_le_pow_left (nextPrime_odd p hpp hp2) 4
    simp only [List.map_cons, List.prod_cons]
    calc ((p + 1) * (L.map (· + 1)).prod) ^ 7
        = (p + 1) ^ 7 * ((L.map (· + 1)).prod) ^ 7 := by ring
      _ ≤ (nextPrime p ^ 4 * p ^ 3) * ((L.map nextPrime).prod ^ 4 * L.prod ^ 3) :=
        Nat.mul_le_mul hp ih'
      _ = (nextPrime p * (L.map nextPrime).prod) ^ 4 * (p * L.prod) ^ 3 := by ring

theorem sigma_pow2 (i : ℕ) : ArithmeticFunction.sigma 1 (2 ^ i) = 2 ^ (i + 1) - 1 := by
  rw [ArithmeticFunction.sigma_one_apply_prime_pow Nat.prime_two]
  induction i with
  | zero => simp
  | succ i ih =>
    rw [Finset.sum_range_succ, ih]
    have : 1 ≤ 2 ^ (i + 1) := Nat.one_le_two_pow
    rw [pow_succ 2 (i + 1)]
    omega

theorem facts (k : ℕ) (hk : InSeq k) :
    2 ≤ k ∧ 2 * k < ArithmeticFunction.sigma 1 k ∧
    (∀ d ∈ k.properDivisors, ArithmeticFunction.sigma 1 d ≤ 2 * d) ∧
    primeShift (k / k.minFac) ≤ 2 * (k / k.minFac) := by
  classical
  obtain ⟨hk1, ⟨hab, hprim⟩, hlt⟩ := hk
  have hk2 : 2 ≤ k := by
    by_contra hc
    have : k = 1 := by omega
    subst this
    simp at hab
  refine ⟨hk2, hab, hprim, ?_⟩
  by_contra hc
  push Not at hc
  set D := k / k.minFac with hD
  have hmp : k.minFac.Prime := Nat.minFac_prime (by omega)
  have hDdvd : D ∣ k := Nat.div_dvd_of_dvd (Nat.minFac_dvd k)
  have hDlt : D < k := Nat.div_lt_self (by omega) hmp.one_lt
  have hDmem : D ∈ k.properDivisors := Nat.mem_properDivisors.2 ⟨hDdvd, hDlt⟩
  have h665 : A378665 k ≤ D := by
    unfold A378665
    apply Finset.sup_le
    intro d hd
    rw [Finset.mem_filter, Nat.mem_divisors] at hd
    obtain ⟨⟨hdk, _⟩, hdna⟩ := hd
    have hdne : d ≠ k := by
      rintro rfl
      unfold NonAbundant at hdna
      omega
    have hdlt : d < k := lt_of_le_of_ne (Nat.le_of_dvd (by omega) hdk) hdne
    obtain ⟨e, he⟩ := hdk
    have hdpos : 0 < d := Nat.pos_of_ne_zero (by rintro rfl; simp at he; omega)
    have he2 : 2 ≤ e := by
      by_contra hc'
      interval_cases e <;> simp at he <;> omega
    have hme : k.minFac ≤ e := Nat.minFac_le_of_dvd he2 ⟨d, by rw [he, mul_comm]⟩
    simp only [id]
    rw [hD, Nat.le_div_iff_mul_le hmp.pos]
    calc d * k.minFac ≤ d * e := Nat.mul_le_mul_left _ hme
      _ = k := he.symm
  have h664 : D ≤ A378664 k := by
    unfold A378664
    apply le_max_of_le_right
    have hmem : D ∈ k.divisors.filter (fun d => NonAbundant d ∧ 2 * d < primeShift d) := by
      rw [Finset.mem_filter, Nat.mem_divisors]
      exact ⟨⟨hDdvd, by omega⟩, hprim D hDmem, hc⟩
    exact Finset.le_sup (f := id) hmem
  omega

theorem sigma6 : ArithmeticFunction.sigma 1 6 = 12 := by
  rw [show (6 : ℕ) = 2 * 3 by norm_num,
    ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (by norm_num),
    sigma_prime 2 Nat.prime_two, sigma_prime 3 Nat.prime_three]
  norm_num

theorem np7 : 11 ≤ nextPrime 7 := by
  obtain ⟨h1, h2⟩ := nextPrime_spec 7
  by_contra hc
  push Not at hc
  interval_cases h : nextPrime 7 <;> norm_num at h1

end OMA.P_oeis_a378738

open OMA.S_oeis_a378738 OMA.P_oeis_a378738 in
theorem OMA.solution : type_of% @OMA.S_oeis_a378738.main := by
  intro k hk
  obtain ⟨hk2, hab, hprim, hshift⟩ := facts k hk
  have hk0 : k ≠ 0 := by omega
  constructor
  · intro hΩ
    by_contra h3
    rw [ArithmeticFunction.cardFactors_apply, List.length_eq_three] at hΩ
    obtain ⟨p, q, r, hL⟩ := hΩ
    have hpr : ∀ x ∈ k.primeFactorsList, x.Prime := fun x hx => Nat.prime_of_mem_primeFactorsList hx
    rw [hL] at hpr
    have hp : p.Prime := hpr p (by simp)
    have hq : q.Prime := hpr q (by simp)
    have hr : r.Prime := hpr r (by simp)
    have hsort := (Nat.primeFactorsList_sorted k).pairwise
    rw [hL] at hsort
    simp only [List.pairwise_cons, List.mem_cons, forall_eq_or_imp,
      List.not_mem_nil, false_imp_iff, implies_true, and_true, List.Pairwise.nil] at hsort
    obtain ⟨⟨hpq, hpr'⟩, hqr⟩ := hsort
    have hkeq : k = p * (q * r) := by
      have := Nat.prod_primeFactorsList hk0
      rw [hL] at this
      simpa using this.symm
    have hsig : ArithmeticFunction.sigma 1 k ≤ (p + 1) * ((q + 1) * (r + 1)) := by
      have := sigma_list_le [p, q, r] (fun x hx => hpr x hx)
      simpa [← hkeq.symm, hkeq] using this
    have hp3 : p ≠ 3 := by rintro rfl; exact h3 (by rw [hkeq]; exact Dvd.dvd.mul_right (dvd_refl 3) _)
    have hq3 : q ≠ 3 := by
      rintro rfl; exact h3 (by rw [hkeq]; exact Dvd.dvd.mul_left (Dvd.dvd.mul_right (dvd_refl 3) _) _)
    have hr3 : r ≠ 3 := by
      rintro rfl; exact h3 (by rw [hkeq]; exact Dvd.dvd.mul_left (Dvd.dvd.mul_left (dvd_refl 3) _) _)
    have five : ∀ x : ℕ, x.Prime → x ≠ 2 → x ≠ 3 → 5 ≤ x := by
      intro x hx h2 h3'
      have := hx.two_le
      by_contra hc
      interval_cases x <;> simp_all <;> norm_num at hx
    by_cases hp2 : p = 2
    · subst hp2
      by_cases hq2 : q = 2
      · subst hq2
        by_cases hr2 : r = 2
        · subst hr2
          have : ArithmeticFunction.sigma 1 8 = 15 := by
            have := sigma_pow2 3
            norm_num at this
            exact this
          rw [hkeq] at hab
          norm_num at hab
          omega
        · have hr5 := five r hr hr2 hr3
          have hcop : Nat.Coprime 4 r := by
            have : Nat.Coprime 2 r := (Nat.coprime_primes Nat.prime_two hr).2 (Ne.symm hr2)
            simpa using Nat.Coprime.pow_left 2 this
          have hs : ArithmeticFunction.sigma 1 k = 7 * (r + 1) := by
            rw [hkeq, ← mul_assoc, show (2 : ℕ) * 2 = 4 by norm_num,
              ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hcop, sigma_prime r hr]
            have := sigma_pow2 2
            norm_num at this
            rw [this]
          rw [hs, hkeq] at hab
          have hr7 : r = 5 := by
            have : r < 7 := by omega
            interval_cases r <;> norm_num at hr <;> omega
          subst hr7
          rw [hkeq] at hshift
          have hm : Nat.minFac (2 * (2 * 5)) = 2 := by norm_num
          rw [hm] at hshift
          norm_num at hshift
          rw [show (10 : ℕ) = 2 * 5 by norm_num, shift_mul 2 5 (by norm_num) (by norm_num),
            shift_prime 2 Nat.prime_two, shift_prime 5 (by norm_num)] at hshift
          have a1 := (nextPrime_spec 2).2
          have a2 := nextPrime_odd 5 (by norm_num) (by norm_num)
          have : 3 * 7 ≤ nextPrime 2 * nextPrime 5 := Nat.mul_le_mul (by omega) (by omega)
          omega
      · have hq5 := five q hq hq2 hq3
        rw [hkeq] at hab hsig
        have hlt : 2 * (2 * (q * r)) < 3 * ((q + 1) * (r + 1)) := by omega
        have hq5' : q = 5 := by
          by_contra hne
          have hq7 : 7 ≤ q := by
            have := five q hq hq2 hq3
            rcases Nat.lt_or_ge q 7 with h | h
            · interval_cases q <;> norm_num at hq <;> omega
            · exact h
          nlinarith
        subst hq5'
        have hr9 : r < 9 := by nlinarith
        have hr57 : r = 5 ∨ r = 7 := by
          interval_cases r <;> norm_num at hr <;> simp
        rcases hr57 with rfl | rfl
        · have hs : ArithmeticFunction.sigma 1 (2 * (5 * 5)) = 93 := by
            rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (by norm_num),
              show (5 : ℕ) * 5 = 5 ^ 2 by norm_num,
              ArithmeticFunction.sigma_one_apply_prime_pow (by norm_num), sigma_prime 2 Nat.prime_two]
            simp [Finset.sum_range_succ]
          rw [hs] at hab
          norm_num at hab
        · rw [hkeq] at hshift
          have hm : Nat.minFac (2 * (5 * 7)) = 2 := by norm_num
          rw [hm] at hshift
          norm_num at hshift
          rw [show (35 : ℕ) = 5 * 7 by norm_num, shift_mul 5 7 (by norm_num) (by norm_num),
            shift_prime 5 (by norm_num), shift_prime 7 (by norm_num)] at hshift
          have a2 := nextPrime_odd 5 (by norm_num) (by norm_num)
          have a3 := np7
          have : 7 * 11 ≤ nextPrime 5 * nextPrime 7 := Nat.mul_le_mul (by omega) a3
          omega
    · have hp5 := five p hp hp2 hp3
      have hq5 : 5 ≤ q := le_trans hp5 hpq
      have hr5 : 5 ≤ r := le_trans hq5 hqr
      rw [hkeq] at hab hsig
      have h1 : 5 * (p + 1) ≤ 6 * p := by omega
      have h2 : 5 * (q + 1) ≤ 6 * q := by omega
      have h3' : 5 * (r + 1) ≤ 6 * r := by omega
      have : 125 * ((p + 1) * ((q + 1) * (r + 1))) ≤ 216 * (p * (q * r)) := by
        calc 125 * ((p + 1) * ((q + 1) * (r + 1)))
            = (5 * (p + 1)) * ((5 * (q + 1)) * (5 * (r + 1))) := by ring
          _ ≤ (6 * p) * ((6 * q) * (6 * r)) :=
            Nat.mul_le_mul h1 (Nat.mul_le_mul h2 h3')
          _ = 216 * (p * (q * r)) := by ring
      omega
  · intro h3
    rcases Nat.even_or_odd k with heven | hodd
    · -- even case
      have h2 : 2 ∣ k := heven.two_dvd
      have hm : k.minFac = 2 := Nat.minFac_eq_two_iff k |>.2 h2
      rw [hm] at hshift
      have h6 : 6 ∣ k := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) h2 h3
      obtain ⟨r, hr⟩ := h6
      have hr0 : r ≠ 0 := by rintro rfl; omega
      have hD : k / 2 = 3 * r := by omega
      rw [hD] at hshift
      have h2r : ¬ 2 ∣ r := by
        rintro ⟨e, rfl⟩
        have he0 : e ≠ 0 := by rintro rfl; omega
        rw [show 3 * (2 * e) = 2 * (3 * e) by ring, shift_mul 2 (3 * e) (by norm_num) (by omega),
          shift_mul 3 e (by norm_num) he0, shift_prime 2 Nat.prime_two,
          shift_prime 3 Nat.prime_three] at hshift
        have a1 := (nextPrime_spec 2).2
        have a2 := nextPrime_odd 3 Nat.prime_three (by norm_num)
        have a3 := shift_ge e he0
        have : 3 * (5 * e) ≤ nextPrime 2 * (nextPrime 3 * primeShift e) :=
          Nat.mul_le_mul (by omega) (Nat.mul_le_mul (by omega) a3)
        omega
      have h3r : ¬ 3 ∣ r := by
        rintro ⟨e, rfl⟩
        have he0 : e ≠ 0 := by rintro rfl; omega
        rw [show 3 * (3 * e) = 3 * (3 * e) by ring, shift_mul 3 (3 * e) (by norm_num) (by omega),
          shift_mul 3 e (by norm_num) he0, shift_prime 3 Nat.prime_three] at hshift
        have a2 := nextPrime_odd 3 Nat.prime_three (by norm_num)
        have a3 := shift_ge e he0
        have : 5 * (5 * e) ≤ nextPrime 3 * (nextPrime 3 * primeShift e) :=
          Nat.mul_le_mul (by omega) (Nat.mul_le_mul (by omega) a3)
        omega
      by_cases hr1 : r = 1
      · subst hr1
        have : ArithmeticFunction.sigma 1 6 = 12 := sigma6
        rw [hr] at hab
        norm_num at hab
        omega
      · set q := r.minFac with hqdef
        have hq : q.Prime := Nat.minFac_prime hr1
        have hqr : q ∣ r := Nat.minFac_dvd r
        have hq2 : q ≠ 2 := by rintro h; rw [h] at hqr; exact h2r hqr
        have hq3 : q ≠ 3 := by rintro h; rw [h] at hqr; exact h3r hqr
        have hqeq : q = r := by
          by_contra hne
          have hqlt : q < r := lt_of_le_of_ne (Nat.le_of_dvd (by omega) hqr) hne
          have hmem : 6 * q ∈ k.properDivisors := by
            rw [Nat.mem_properDivisors, hr]
            exact ⟨Nat.mul_dvd_mul_left 6 hqr, by omega⟩
          have hle := hprim _ hmem
          have hcop : Nat.Coprime 6 q := by
            rw [show (6 : ℕ) = 2 * 3 by norm_num, Nat.coprime_mul_iff_left]
            exact ⟨(Nat.coprime_primes Nat.prime_two hq).2 (Ne.symm hq2),
              (Nat.coprime_primes Nat.prime_three hq).2 (Ne.symm hq3)⟩
          rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hcop,
            sigma_prime q hq] at hle
          have : ArithmeticFunction.sigma 1 6 = 12 := sigma6
          rw [this] at hle
          omega
        have hrp : r.Prime := hqeq ▸ hq
        rw [hr, show (6 : ℕ) * r = 2 * (3 * r) by ring,
          ArithmeticFunction.cardFactors_mul (by norm_num) (by omega),
          ArithmeticFunction.cardFactors_mul (by norm_num) hr0,
          ArithmeticFunction.cardFactors_apply_prime Nat.prime_two,
          ArithmeticFunction.cardFactors_apply_prime Nat.prime_three,
          ArithmeticFunction.cardFactors_apply_prime hrp]
    · -- odd case: impossible
      exfalso
      have hn2 : ¬ 2 ∣ k := by
        rintro h; obtain ⟨m, hm⟩ := hodd; omega
      have hm3 : k.minFac = 3 := by
        have hle : k.minFac ≤ 3 := Nat.minFac_le_of_dvd (by norm_num) h3
        have hge : 2 ≤ k.minFac := (Nat.minFac_prime (by omega)).two_le
        have hne : k.minFac ≠ 2 := fun h => hn2 ((Nat.minFac_eq_two_iff k).1 h)
        omega
      rw [hm3] at hshift
      obtain ⟨D, hD⟩ := h3
      have hD0 : D ≠ 0 := by rintro rfl; omega
      have hkD : k / 3 = D := by omega
      rw [hkD] at hshift
      have hT : 3 * primeShift k ≤ 10 * k := by
        rw [hD, shift_mul 3 D (by norm_num) hD0, shift_prime 3 Nat.prime_three]
        have := nextPrime_le 3 5 (by norm_num) (by norm_num)
        have : nextPrime 3 * primeShift D ≤ 5 * (2 * D) := Nat.mul_le_mul this hshift
        omega
      set L := k.primeFactorsList with hLdef
      have hLp : ∀ p ∈ L, p.Prime ∧ p ≠ 2 := by
        intro p hp
        refine ⟨Nat.prime_of_mem_primeFactorsList hp, ?_⟩
        rintro rfl
        exact hn2 (Nat.dvd_of_mem_primeFactorsList hp)
      have hkey := key_odd L hLp
      have hprod : L.prod = k := Nat.prod_primeFactorsList hk0
      have hS : ArithmeticFunction.sigma 1 k ≤ (L.map (· + 1)).prod := by
        have := sigma_list_le L (fun p hp => (hLp p hp).1)
        rwa [hprod] at this
      rw [← shift_eq k hk0, hprod] at hkey
      set S := (L.map (· + 1)).prod
      set T := primeShift k
      have h1 : (2 * k) ^ 7 < S ^ 7 := Nat.pow_lt_pow_left (lt_of_lt_of_le hab hS) (by norm_num)
      have h2 : (3 * T) ^ 4 ≤ (10 * k) ^ 4 := Nat.pow_le_pow_left hT 4
      have h3' : 81 * (2 * k) ^ 7 < (3 * T) ^ 4 * k ^ 3 := by
        calc 81 * (2 * k) ^ 7 < 81 * S ^ 7 := by omega
          _ ≤ 81 * (T ^ 4 * k ^ 3) := Nat.mul_le_mul_left _ hkey
          _ = (3 * T) ^ 4 * k ^ 3 := by ring
      have h4 : (3 * T) ^ 4 * k ^ 3 ≤ (10 * k) ^ 4 * k ^ 3 := Nat.mul_le_mul_right _ h2
      have h5 : 81 * (2 * k) ^ 7 < (10 * k) ^ 4 * k ^ 3 := lt_of_lt_of_le h3' h4
      have e1 : 81 * (2 * k) ^ 7 = 10368 * k ^ 7 := by ring
      have e2 : (10 * k) ^ 4 * k ^ 3 = 10000 * k ^ 7 := by ring
      rw [e1, e2] at h5
      omega
