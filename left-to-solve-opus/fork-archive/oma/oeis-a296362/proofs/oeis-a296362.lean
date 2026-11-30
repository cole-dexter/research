import OMAStatements.S_oeis_a296362

/-! Proof of the g.f. of A296362. Each necklace count A241926(i, n*(10-i)) is rewritten as a sum of
terms T e c J n = [e | n] * binomial(J-1+c*(n/e), J-1); each such sequence is annihilated (beyond
degree e*J) by (1-X^e)^J, a factor of the denominator, by vanishing of the J-th finite difference of
a polynomial of degree J-1. The g.f. identity then reduces to a polynomial identity. -/


namespace A296362H
open PowerSeries Finset OMA.S_oeis_a296362

theorem ann (c J y : ℕ) (hJ : 0 < J) :
    ∑ k ∈ range (J + 1), (-1 : ℚ) ^ (J - k) * (J.choose k : ℚ) *
      (((J - 1 + c * (y + k)).choose (J - 1) : ℕ) : ℚ) = 0 := by
  set P : Polynomial ℚ := (descPochhammer ℚ (J - 1)).comp
      (Polynomial.C ((J - 1 : ℕ) : ℚ) + Polynomial.C (c : ℚ) * Polynomial.X) *
      Polynomial.C (((J - 1).factorial : ℚ)⁻¹) with hP
  have hev : ∀ x : ℕ, P.eval (x : ℚ) = (((J - 1 + c * x).choose (J - 1) : ℕ) : ℚ) := by
    intro x
    rw [Nat.cast_choose_eq_descPochhammer_div, hP]
    simp [Polynomial.eval_comp, div_eq_mul_inv]
  have hdeg : P.natDegree < J := by
    have h1 : P.natDegree ≤ J - 1 := by
      rw [hP]
      refine (Polynomial.natDegree_mul_le).trans ?_
      rw [Polynomial.natDegree_C, add_zero]
      refine (Polynomial.natDegree_comp_le).trans ?_
      rw [descPochhammer_natDegree]
      have : (Polynomial.C ((J - 1 : ℕ) : ℚ) + Polynomial.C (c : ℚ) * Polynomial.X).natDegree ≤ 1 := by
        refine (Polynomial.natDegree_add_le _ _).trans ?_
        simp only [Polynomial.natDegree_C, zero_le, max_le_iff, true_and]
        exact (Polynomial.natDegree_C_mul_le _ _).trans (by simp)
      calc (J - 1) * _ ≤ (J - 1) * 1 := Nat.mul_le_mul_left _ this
        _ = J - 1 := by ring
    omega
  have h := congrFun (Polynomial.fwdDiff_iter_eq_zero_of_degree_lt hdeg) (y : ℚ)
  rw [fwdDiff_iter_eq_sum_shift] at h
  simp only [Pi.zero_apply] at h
  rw [← h]
  refine sum_congr rfl fun k hk => ?_
  rw [zsmul_eq_mul, nsmul_eq_mul, mul_one]
  have : ((y : ℚ) + (k : ℚ)) = ((y + k : ℕ) : ℚ) := by push_cast; ring
  rw [this, hev]
  push_cast
  ring

noncomputable def T (e c J n : ℕ) : ℚ :=
  if e ∣ n then (((J - 1 + c * (n / e)).choose (J - 1) : ℕ) : ℚ) else 0

theorem pow_expand (e J : ℕ) : ((1 : ℚ⟦X⟧) - X ^ e) ^ J =
    ∑ m ∈ range (J + 1), C ((-1 : ℚ) ^ m * (J.choose m : ℚ)) * X ^ (e * m) := by
  rw [sub_eq_add_neg, add_comm, add_pow]
  refine sum_congr rfl fun m _ => ?_
  rw [neg_pow, one_pow, mul_one, map_mul, map_pow, map_neg, map_one, map_natCast, pow_mul]
  ring

theorem coeff_gen (e c J n : ℕ) : coeff n (((1 : ℚ⟦X⟧) - X ^ e) ^ J * PowerSeries.mk (T e c J)) =
    ∑ m ∈ range (J + 1), (-1 : ℚ) ^ m * (J.choose m : ℚ) *
      (if e * m ≤ n then T e c J (n - e * m) else 0) := by
  rw [pow_expand, sum_mul, map_sum]
  refine sum_congr rfl fun m _ => ?_
  rw [mul_assoc, coeff_C_mul, coeff_X_pow_mul', PowerSeries.coeff_mk]

theorem coeff_big (e c J n : ℕ) (he : 0 < e) (hJ : 0 < J) (hn : e * J ≤ n) :
    coeff n (((1 : ℚ⟦X⟧) - X ^ e) ^ J * PowerSeries.mk (T e c J)) = 0 := by
  rw [coeff_gen]
  have hle : ∀ m ∈ range (J + 1), e * m ≤ n := fun m hm => by
    have := mem_range.1 hm
    calc e * m ≤ e * J := Nat.mul_le_mul_left _ (by omega)
      _ ≤ n := hn
  rw [sum_congr rfl fun m hm => by rw [if_pos (hle m hm)]]
  by_cases hd : e ∣ n
  · obtain ⟨q, rfl⟩ := hd
    have hq : J ≤ q := by
      by_contra h
      have : e * q < e * J := Nat.mul_lt_mul_of_pos_left (by omega) he
      omega
    have key := ann c J (q - J) hJ
    rw [← sum_range_reflect] at key
    rw [← key]
    refine sum_congr rfl fun m hm => ?_
    have hm' : m ≤ J := by have := mem_range.1 hm; omega
    have h1 : e * q - e * m = e * (q - m) := by rw [Nat.mul_sub]
    have h2 : J + 1 - 1 - m = J - m := by omega
    have h3 : J - (J - m) = m := by omega
    have h4 : q - J + (J - m) = q - m := by omega
    rw [h1, h2, h3, h4, Nat.choose_symm hm', T, if_pos (Dvd.intro _ rfl),
      Nat.mul_div_cancel_left _ he]
  · refine sum_eq_zero fun m hm => ?_
    have : ¬ e ∣ n - e * m := by
      intro h
      apply hd
      have := (Nat.dvd_add_right h).2 (Dvd.intro m rfl)
      rwa [Nat.sub_add_cancel (hle m hm)] at this
    simp [T, this]

theorem U_eq (i k : ℕ) (hi : 0 < i) : U i k =
    (∑ d ∈ i.divisors, if d ∣ k then (Nat.totient d : ℚ) *
      ((((i + k) / d - 1).choose (i / d - 1) : ℕ) : ℚ) else 0) / i := by
  have hset : (Nat.gcd i k).divisors = i.divisors.filter (· ∣ k) := by
    ext d
    simp only [Nat.mem_divisors, mem_filter, Nat.dvd_gcd_iff]
    constructor
    · rintro ⟨⟨h1, h2⟩, _⟩; exact ⟨⟨h1, hi.ne'⟩, h2⟩
    · rintro ⟨⟨h1, _⟩, h2⟩; exact ⟨⟨h1, h2⟩, (Nat.gcd_pos_of_pos_left _ hi).ne'⟩
  rw [U, hset, sum_filter, sum_div, sum_div]
  refine sum_congr rfl fun d hd => ?_
  split_ifs with hdk
  · have hdi := Nat.dvd_of_mem_divisors hd
    obtain ⟨j, hj⟩ := hdi
    obtain ⟨l, hl⟩ := hdk
    have hd0 : 0 < d := Nat.pos_of_mem_divisors hd
    have hj0 : 0 < j := by
      rcases Nat.eq_zero_or_pos j with h | h
      · subst h; omega
      · exact h
    have e1 : (i + k) / d = j + l := by
      rw [hj, hl, ← Nat.mul_add, Nat.mul_div_cancel_left _ hd0]
    have e2 : i / d = j := by rw [hj, Nat.mul_div_cancel_left _ hd0]
    rw [e1, e2]
    have key : ((j + l).choose j : ℚ) * j = (j + l) * ((j + l - 1).choose (j - 1) : ℚ) := by
      obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
      have := Nat.add_one_mul_choose_eq (j' + l) j'
      have h3 : j' + 1 + l - 1 = j' + l := by omega
      rw [h3, Nat.add_sub_cancel, show j' + 1 + l = j' + l + 1 by ring]
      have h4 : (((j' + l + 1) * (j' + l).choose j' : ℕ) : ℚ) =
          (((j' + l + 1).choose (j' + 1) * (j' + 1) : ℕ) : ℚ) := by rw [this]
      push_cast at h4 ⊢
      linarith
    have hik : ((i + k : ℕ) : ℚ) = (d : ℚ) * (j + l) := by rw [hj, hl]; push_cast; ring
    have hi' : ((i : ℕ) : ℚ) = (d : ℚ) * j := by rw [hj]; push_cast; ring
    push_cast at hik hi' ⊢
    rw [hik, hi']
    have hd0' : (d : ℚ) ≠ 0 := by exact_mod_cast hd0.ne'
    have hj0' : (j : ℚ) ≠ 0 := by exact_mod_cast hj0.ne'
    have hjl : ((j : ℚ) + l) ≠ 0 := by positivity
    field_simp
    exact key
  · simp

theorem U_zero (n : ℕ) (hn : 1 ≤ n) : U 0 (n * (10 - 0)) = 1 := by
  have hk : 0 < n * (10 - 0) := by omega
  unfold U
  simp only [Nat.gcd_zero_left, Nat.zero_div, Nat.choose_zero_right, Nat.cast_one, mul_one, zero_add]
  rw [← Nat.cast_sum, Nat.sum_totient]
  have : ((n * (10 - 0) : ℕ) : ℚ) ≠ 0 := by exact_mod_cast hk.ne'
  field_simp
  simp

theorem U_ten (n : ℕ) : U 10 (n * (10 - 10)) = 1 := by
  unfold U
  simp only [Nat.sub_self, mul_zero, Nat.gcd_zero_right, add_zero, Nat.choose_self, Nat.cast_one, mul_one]
  rw [← Nat.cast_sum, Nat.sum_totient]
  norm_num

theorem T101 (n : ℕ) : T 1 0 1 n = 1 := by
  simp [T]

theorem inst_1_1 (n : ℕ) : (if 1 ∣ n * (10 - 1) then ((Nat.totient 1 : ℕ) : ℚ) *
    ((((1 + n * (10 - 1)) / 1 - 1).choose (1 / 1 - 1) : ℕ) : ℚ) else 0) = (1 : ℚ) * T 1 9 1 n := by
  have hphi : Nat.totient 1 = 1 := by decide
  unfold T
  by_cases h : 1 ∣ n
  · have h1 : 1 ∣ n * (10 - 1) := by omega
    have h2 : (1 + n * (10 - 1)) / 1 - 1 = 1 - 1 + 9 * (n / 1) := by omega
    have h3 : 1 / 1 - 1 = 1 - 1 := by norm_num
    rw [if_pos h1, if_pos h, h2, h3, hphi]
    push_cast
    ring
  · have h1 : ¬ 1 ∣ n * (10 - 1) := by omega
    rw [if_neg h1, if_neg h]
    simp
theorem inst_2_1 (n : ℕ) : (if 1 ∣ n * (10 - 2) then ((Nat.totient 1 : ℕ) : ℚ) *
    ((((2 + n * (10 - 2)) / 1 - 1).choose (2 / 1 - 1) : ℕ) : ℚ) else 0) = (1 : ℚ) * T 1 8 2 n := by
  have hphi : Nat.totient 1 = 1 := by decide
  unfold T
  by_cases h : 1 ∣ n
  · have h1 : 1 ∣ n * (10 - 2) := by omega
    have h2 : (2 + n * (10 - 2)) / 1 - 1 = 2 - 1 + 8 * (n / 1) := by omega
    have h3 : 2 / 1 - 1 = 2 - 1 := by norm_num
    rw [if_pos h1, if_pos h, h2, h3, hphi]
    push_cast
    ring
  · have h1 : ¬ 1 ∣ n * (10 - 2) := by omega
    rw [if_neg h1, if_neg h]
    simp
theorem inst_2_2 (n : ℕ) : (if 2 ∣ n * (10 - 2) then ((Nat.totient 2 : ℕ) : ℚ) *
    ((((2 + n * (10 - 2)) / 2 - 1).choose (2 / 2 - 1) : ℕ) : ℚ) else 0) = (1 : ℚ) * T 1 4 1 n := by
  have hphi : Nat.totient 2 = 1 := by decide
  unfold T
  by_cases h : 1 ∣ n
  · have h1 : 2 ∣ n * (10 - 2) := by omega
    have h2 : (2 + n * (10 - 2)) / 2 - 1 = 1 - 1 + 4 * (n / 1) := by omega
    have h3 : 2 / 2 - 1 = 1 - 1 := by norm_num
    rw [if_pos h1, if_pos h, h2, h3, hphi]
    push_cast
    ring
  · have h1 : ¬ 2 ∣ n * (10 - 2) := by omega
    rw [if_neg h1, if_neg h]
    simp
theorem inst_3_1 (n : ℕ) : (if 1 ∣ n * (10 - 3) then ((Nat.totient 1 : ℕ) : ℚ) *
    ((((3 + n * (10 - 3)) / 1 - 1).choose (3 / 1 - 1) : ℕ) : ℚ) else 0) = (1 : ℚ) * T 1 7 3 n := by
  have hphi : Nat.totient 1 = 1 := by decide
  unfold T
  by_cases h : 1 ∣ n
  · have h1 : 1 ∣ n * (10 - 3) := by omega
    have h2 : (3 + n * (10 - 3)) / 1 - 1 = 3 - 1 + 7 * (n / 1) := by omega
    have h3 : 3 / 1 - 1 = 3 - 1 := by norm_num
    rw [if_pos h1, if_pos h, h2, h3, hphi]
    push_cast
    ring
  · have h1 : ¬ 1 ∣ n * (10 - 3) := by omega
    rw [if_neg h1, if_neg h]
    simp
theorem inst_3_3 (n : ℕ) : (if 3 ∣ n * (10 - 3) then ((Nat.totient 3 : ℕ) : ℚ) *
    ((((3 + n * (10 - 3)) / 3 - 1).choose (3 / 3 - 1) : ℕ) : ℚ) else 0) = (2 : ℚ) * T 3 7 1 n := by
  have hphi : Nat.totient 3 = 2 := by decide
  unfold T
  by_cases h : 3 ∣ n
  · have h1 : 3 ∣ n * (10 - 3) := by omega
    have h2 : (3 + n * (10 - 3)) / 3 - 1 = 1 - 1 + 7 * (n / 3) := by omega
    have h3 : 3 / 3 - 1 = 1 - 1 := by norm_num
    rw [if_pos h1, if_pos h, h2, h3, hphi]
    push_cast
    ring
  · have h1 : ¬ 3 ∣ n * (10 - 3) := by omega
    rw [if_neg h1, if_neg h]
    simp
theorem inst_4_1 (n : ℕ) : (if 1 ∣ n * (10 - 4) then ((Nat.totient 1 : ℕ) : ℚ) *
    ((((4 + n * (10 - 4)) / 1 - 1).choose (4 / 1 - 1) : ℕ) : ℚ) else 0) = (1 : ℚ) * T 1 6 4 n := by
  have hphi : Nat.totient 1 = 1 := by decide
  unfold T
  by_cases h : 1 ∣ n
  · have h1 : 1 ∣ n * (10 - 4) := by omega
    have h2 : (4 + n * (10 - 4)) / 1 - 1 = 4 - 1 + 6 * (n / 1) := by omega
    have h3 : 4 / 1 - 1 = 4 - 1 := by norm_num
    rw [if_pos h1, if_pos h, h2, h3, hphi]
    push_cast
    ring
  · have h1 : ¬ 1 ∣ n * (10 - 4) := by omega
    rw [if_neg h1, if_neg h]
    simp
theorem inst_4_2 (n : ℕ) : (if 2 ∣ n * (10 - 4) then ((Nat.totient 2 : ℕ) : ℚ) *
    ((((4 + n * (10 - 4)) / 2 - 1).choose (4 / 2 - 1) : ℕ) : ℚ) else 0) = (1 : ℚ) * T 1 3 2 n := by
  have hphi : Nat.totient 2 = 1 := by decide
  unfold T
  by_cases h : 1 ∣ n
  · have h1 : 2 ∣ n * (10 - 4) := by omega
    have h2 : (4 + n * (10 - 4)) / 2 - 1 = 2 - 1 + 3 * (n / 1) := by omega
    have h3 : 4 / 2 - 1 = 2 - 1 := by norm_num
    rw [if_pos h1, if_pos h, h2, h3, hphi]
    push_cast
    ring
  · have h1 : ¬ 2 ∣ n * (10 - 4) := by omega
    rw [if_neg h1, if_neg h]
    simp
theorem inst_4_4 (n : ℕ) : (if 4 ∣ n * (10 - 4) then ((Nat.totient 4 : ℕ) : ℚ) *
    ((((4 + n * (10 - 4)) / 4 - 1).choose (4 / 4 - 1) : ℕ) : ℚ) else 0) = (2 : ℚ) * T 2 3 1 n := by
  have hphi : Nat.totient 4 = 2 := by decide
  unfold T
  by_cases h : 2 ∣ n
  · have h1 : 4 ∣ n * (10 - 4) := by omega
    have h2 : (4 + n * (10 - 4)) / 4 - 1 = 1 - 1 + 3 * (n / 2) := by omega
    have h3 : 4 / 4 - 1 = 1 - 1 := by norm_num
    rw [if_pos h1, if_pos h, h2, h3, hphi]
    push_cast
    ring
  · have h1 : ¬ 4 ∣ n * (10 - 4) := by omega
    rw [if_neg h1, if_neg h]
    simp
theorem inst_5_1 (n : ℕ) : (if 1 ∣ n * (10 - 5) then ((Nat.totient 1 : ℕ) : ℚ) *
    ((((5 + n * (10 - 5)) / 1 - 1).choose (5 / 1 - 1) : ℕ) : ℚ) else 0) = (1 : ℚ) * T 1 5 5 n := by
  have hphi : Nat.totient 1 = 1 := by decide
  unfold T
  by_cases h : 1 ∣ n
  · have h1 : 1 ∣ n * (10 - 5) := by omega
    have h2 : (5 + n * (10 - 5)) / 1 - 1 = 5 - 1 + 5 * (n / 1) := by omega
    have h3 : 5 / 1 - 1 = 5 - 1 := by norm_num
    rw [if_pos h1, if_pos h, h2, h3, hphi]
    push_cast
    ring
  · have h1 : ¬ 1 ∣ n * (10 - 5) := by omega
    rw [if_neg h1, if_neg h]
    simp
theorem inst_5_5 (n : ℕ) : (if 5 ∣ n * (10 - 5) then ((Nat.totient 5 : ℕ) : ℚ) *
    ((((5 + n * (10 - 5)) / 5 - 1).choose (5 / 5 - 1) : ℕ) : ℚ) else 0) = (4 : ℚ) * T 1 1 1 n := by
  have hphi : Nat.totient 5 = 4 := by decide
  unfold T
  by_cases h : 1 ∣ n
  · have h1 : 5 ∣ n * (10 - 5) := by omega
    have h2 : (5 + n * (10 - 5)) / 5 - 1 = 1 - 1 + 1 * (n / 1) := by omega
    have h3 : 5 / 5 - 1 = 1 - 1 := by norm_num
    rw [if_pos h1, if_pos h, h2, h3, hphi]
    push_cast
    ring
  · have h1 : ¬ 5 ∣ n * (10 - 5) := by omega
    rw [if_neg h1, if_neg h]
    simp
theorem inst_6_1 (n : ℕ) : (if 1 ∣ n * (10 - 6) then ((Nat.totient 1 : ℕ) : ℚ) *
    ((((6 + n * (10 - 6)) / 1 - 1).choose (6 / 1 - 1) : ℕ) : ℚ) else 0) = (1 : ℚ) * T 1 4 6 n := by
  have hphi : Nat.totient 1 = 1 := by decide
  unfold T
  by_cases h : 1 ∣ n
  · have h1 : 1 ∣ n * (10 - 6) := by omega
    have h2 : (6 + n * (10 - 6)) / 1 - 1 = 6 - 1 + 4 * (n / 1) := by omega
    have h3 : 6 / 1 - 1 = 6 - 1 := by norm_num
    rw [if_pos h1, if_pos h, h2, h3, hphi]
    push_cast
    ring
  · have h1 : ¬ 1 ∣ n * (10 - 6) := by omega
    rw [if_neg h1, if_neg h]
    simp
theorem inst_6_2 (n : ℕ) : (if 2 ∣ n * (10 - 6) then ((Nat.totient 2 : ℕ) : ℚ) *
    ((((6 + n * (10 - 6)) / 2 - 1).choose (6 / 2 - 1) : ℕ) : ℚ) else 0) = (1 : ℚ) * T 1 2 3 n := by
  have hphi : Nat.totient 2 = 1 := by decide
  unfold T
  by_cases h : 1 ∣ n
  · have h1 : 2 ∣ n * (10 - 6) := by omega
    have h2 : (6 + n * (10 - 6)) / 2 - 1 = 3 - 1 + 2 * (n / 1) := by omega
    have h3 : 6 / 2 - 1 = 3 - 1 := by norm_num
    rw [if_pos h1, if_pos h, h2, h3, hphi]
    push_cast
    ring
  · have h1 : ¬ 2 ∣ n * (10 - 6) := by omega
    rw [if_neg h1, if_neg h]
    simp
theorem inst_6_3 (n : ℕ) : (if 3 ∣ n * (10 - 6) then ((Nat.totient 3 : ℕ) : ℚ) *
    ((((6 + n * (10 - 6)) / 3 - 1).choose (6 / 3 - 1) : ℕ) : ℚ) else 0) = (2 : ℚ) * T 3 4 2 n := by
  have hphi : Nat.totient 3 = 2 := by decide
  unfold T
  by_cases h : 3 ∣ n
  · have h1 : 3 ∣ n * (10 - 6) := by omega
    have h2 : (6 + n * (10 - 6)) / 3 - 1 = 2 - 1 + 4 * (n / 3) := by omega
    have h3 : 6 / 3 - 1 = 2 - 1 := by norm_num
    rw [if_pos h1, if_pos h, h2, h3, hphi]
    push_cast
    ring
  · have h1 : ¬ 3 ∣ n * (10 - 6) := by omega
    rw [if_neg h1, if_neg h]
    simp
theorem inst_6_6 (n : ℕ) : (if 6 ∣ n * (10 - 6) then ((Nat.totient 6 : ℕ) : ℚ) *
    ((((6 + n * (10 - 6)) / 6 - 1).choose (6 / 6 - 1) : ℕ) : ℚ) else 0) = (2 : ℚ) * T 3 2 1 n := by
  have hphi : Nat.totient 6 = 2 := by decide
  unfold T
  by_cases h : 3 ∣ n
  · have h1 : 6 ∣ n * (10 - 6) := by omega
    have h2 : (6 + n * (10 - 6)) / 6 - 1 = 1 - 1 + 2 * (n / 3) := by omega
    have h3 : 6 / 6 - 1 = 1 - 1 := by norm_num
    rw [if_pos h1, if_pos h, h2, h3, hphi]
    push_cast
    ring
  · have h1 : ¬ 6 ∣ n * (10 - 6) := by omega
    rw [if_neg h1, if_neg h]
    simp
theorem inst_7_1 (n : ℕ) : (if 1 ∣ n * (10 - 7) then ((Nat.totient 1 : ℕ) : ℚ) *
    ((((7 + n * (10 - 7)) / 1 - 1).choose (7 / 1 - 1) : ℕ) : ℚ) else 0) = (1 : ℚ) * T 1 3 7 n := by
  have hphi : Nat.totient 1 = 1 := by decide
  unfold T
  by_cases h : 1 ∣ n
  · have h1 : 1 ∣ n * (10 - 7) := by omega
    have h2 : (7 + n * (10 - 7)) / 1 - 1 = 7 - 1 + 3 * (n / 1) := by omega
    have h3 : 7 / 1 - 1 = 7 - 1 := by norm_num
    rw [if_pos h1, if_pos h, h2, h3, hphi]
    push_cast
    ring
  · have h1 : ¬ 1 ∣ n * (10 - 7) := by omega
    rw [if_neg h1, if_neg h]
    simp
theorem inst_7_7 (n : ℕ) : (if 7 ∣ n * (10 - 7) then ((Nat.totient 7 : ℕ) : ℚ) *
    ((((7 + n * (10 - 7)) / 7 - 1).choose (7 / 7 - 1) : ℕ) : ℚ) else 0) = (6 : ℚ) * T 7 3 1 n := by
  have hphi : Nat.totient 7 = 6 := by decide
  unfold T
  by_cases h : 7 ∣ n
  · have h1 : 7 ∣ n * (10 - 7) := by omega
    have h2 : (7 + n * (10 - 7)) / 7 - 1 = 1 - 1 + 3 * (n / 7) := by omega
    have h3 : 7 / 7 - 1 = 1 - 1 := by norm_num
    rw [if_pos h1, if_pos h, h2, h3, hphi]
    push_cast
    ring
  · have h1 : ¬ 7 ∣ n * (10 - 7) := by omega
    rw [if_neg h1, if_neg h]
    simp
theorem inst_8_1 (n : ℕ) : (if 1 ∣ n * (10 - 8) then ((Nat.totient 1 : ℕ) : ℚ) *
    ((((8 + n * (10 - 8)) / 1 - 1).choose (8 / 1 - 1) : ℕ) : ℚ) else 0) = (1 : ℚ) * T 1 2 8 n := by
  have hphi : Nat.totient 1 = 1 := by decide
  unfold T
  by_cases h : 1 ∣ n
  · have h1 : 1 ∣ n * (10 - 8) := by omega
    have h2 : (8 + n * (10 - 8)) / 1 - 1 = 8 - 1 + 2 * (n / 1) := by omega
    have h3 : 8 / 1 - 1 = 8 - 1 := by norm_num
    rw [if_pos h1, if_pos h, h2, h3, hphi]
    push_cast
    ring
  · have h1 : ¬ 1 ∣ n * (10 - 8) := by omega
    rw [if_neg h1, if_neg h]
    simp
theorem inst_8_2 (n : ℕ) : (if 2 ∣ n * (10 - 8) then ((Nat.totient 2 : ℕ) : ℚ) *
    ((((8 + n * (10 - 8)) / 2 - 1).choose (8 / 2 - 1) : ℕ) : ℚ) else 0) = (1 : ℚ) * T 1 1 4 n := by
  have hphi : Nat.totient 2 = 1 := by decide
  unfold T
  by_cases h : 1 ∣ n
  · have h1 : 2 ∣ n * (10 - 8) := by omega
    have h2 : (8 + n * (10 - 8)) / 2 - 1 = 4 - 1 + 1 * (n / 1) := by omega
    have h3 : 8 / 2 - 1 = 4 - 1 := by norm_num
    rw [if_pos h1, if_pos h, h2, h3, hphi]
    push_cast
    ring
  · have h1 : ¬ 2 ∣ n * (10 - 8) := by omega
    rw [if_neg h1, if_neg h]
    simp
theorem inst_8_4 (n : ℕ) : (if 4 ∣ n * (10 - 8) then ((Nat.totient 4 : ℕ) : ℚ) *
    ((((8 + n * (10 - 8)) / 4 - 1).choose (8 / 4 - 1) : ℕ) : ℚ) else 0) = (2 : ℚ) * T 2 1 2 n := by
  have hphi : Nat.totient 4 = 2 := by decide
  unfold T
  by_cases h : 2 ∣ n
  · have h1 : 4 ∣ n * (10 - 8) := by omega
    have h2 : (8 + n * (10 - 8)) / 4 - 1 = 2 - 1 + 1 * (n / 2) := by omega
    have h3 : 8 / 4 - 1 = 2 - 1 := by norm_num
    rw [if_pos h1, if_pos h, h2, h3, hphi]
    push_cast
    ring
  · have h1 : ¬ 4 ∣ n * (10 - 8) := by omega
    rw [if_neg h1, if_neg h]
    simp
theorem inst_8_8 (n : ℕ) : (if 8 ∣ n * (10 - 8) then ((Nat.totient 8 : ℕ) : ℚ) *
    ((((8 + n * (10 - 8)) / 8 - 1).choose (8 / 8 - 1) : ℕ) : ℚ) else 0) = (4 : ℚ) * T 4 1 1 n := by
  have hphi : Nat.totient 8 = 4 := by decide
  unfold T
  by_cases h : 4 ∣ n
  · have h1 : 8 ∣ n * (10 - 8) := by omega
    have h2 : (8 + n * (10 - 8)) / 8 - 1 = 1 - 1 + 1 * (n / 4) := by omega
    have h3 : 8 / 8 - 1 = 1 - 1 := by norm_num
    rw [if_pos h1, if_pos h, h2, h3, hphi]
    push_cast
    ring
  · have h1 : ¬ 8 ∣ n * (10 - 8) := by omega
    rw [if_neg h1, if_neg h]
    simp
theorem inst_9_1 (n : ℕ) : (if 1 ∣ n * (10 - 9) then ((Nat.totient 1 : ℕ) : ℚ) *
    ((((9 + n * (10 - 9)) / 1 - 1).choose (9 / 1 - 1) : ℕ) : ℚ) else 0) = (1 : ℚ) * T 1 1 9 n := by
  have hphi : Nat.totient 1 = 1 := by decide
  unfold T
  by_cases h : 1 ∣ n
  · have h1 : 1 ∣ n * (10 - 9) := by omega
    have h2 : (9 + n * (10 - 9)) / 1 - 1 = 9 - 1 + 1 * (n / 1) := by omega
    have h3 : 9 / 1 - 1 = 9 - 1 := by norm_num
    rw [if_pos h1, if_pos h, h2, h3, hphi]
    push_cast
    ring
  · have h1 : ¬ 1 ∣ n * (10 - 9) := by omega
    rw [if_neg h1, if_neg h]
    simp
theorem inst_9_3 (n : ℕ) : (if 3 ∣ n * (10 - 9) then ((Nat.totient 3 : ℕ) : ℚ) *
    ((((9 + n * (10 - 9)) / 3 - 1).choose (9 / 3 - 1) : ℕ) : ℚ) else 0) = (2 : ℚ) * T 3 1 3 n := by
  have hphi : Nat.totient 3 = 2 := by decide
  unfold T
  by_cases h : 3 ∣ n
  · have h1 : 3 ∣ n * (10 - 9) := by omega
    have h2 : (9 + n * (10 - 9)) / 3 - 1 = 3 - 1 + 1 * (n / 3) := by omega
    have h3 : 9 / 3 - 1 = 3 - 1 := by norm_num
    rw [if_pos h1, if_pos h, h2, h3, hphi]
    push_cast
    ring
  · have h1 : ¬ 3 ∣ n * (10 - 9) := by omega
    rw [if_neg h1, if_neg h]
    simp
theorem inst_9_9 (n : ℕ) : (if 9 ∣ n * (10 - 9) then ((Nat.totient 9 : ℕ) : ℚ) *
    ((((9 + n * (10 - 9)) / 9 - 1).choose (9 / 9 - 1) : ℕ) : ℚ) else 0) = (6 : ℚ) * T 9 1 1 n := by
  have hphi : Nat.totient 9 = 6 := by decide
  unfold T
  by_cases h : 9 ∣ n
  · have h1 : 9 ∣ n * (10 - 9) := by omega
    have h2 : (9 + n * (10 - 9)) / 9 - 1 = 1 - 1 + 1 * (n / 9) := by omega
    have h3 : 9 / 9 - 1 = 1 - 1 := by norm_num
    rw [if_pos h1, if_pos h, h2, h3, hphi]
    push_cast
    ring
  · have h1 : ¬ 9 ∣ n * (10 - 9) := by omega
    rw [if_neg h1, if_neg h]
    simp
theorem E_eq (n : ℕ) (hn : 1 ≤ n) : 2520 * (2 * ∑ i ∈ Finset.range 11, U i (n * (10 - i))) =
    5040 * T 1 9 1 n + 2520 * T 1 8 2 n + 2520 * T 1 4 1 n + 1680 * T 1 7 3 n + 3360 * T 3 7 1 n + 1260 * T 1 6 4 n + 1260 * T 1 3 2 n + 2520 * T 2 3 1 n + 1008 * T 1 5 5 n + 4032 * T 1 1 1 n + 840 * T 1 4 6 n + 840 * T 1 2 3 n + 1680 * T 3 4 2 n + 1680 * T 3 2 1 n + 720 * T 1 3 7 n + 4320 * T 7 3 1 n + 630 * T 1 2 8 n + 630 * T 1 1 4 n + 1260 * T 2 1 2 n + 2520 * T 4 1 1 n + 560 * T 1 1 9 n + 1120 * T 3 1 3 n + 3360 * T 9 1 1 n + 10080 * T 1 0 1 n := by
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  rw [U_zero _ (by omega), U_ten]
  rw [U_eq 1 _ (by norm_num)]
  rw [U_eq 2 _ (by norm_num)]
  rw [U_eq 3 _ (by norm_num)]
  rw [U_eq 4 _ (by norm_num)]
  rw [U_eq 5 _ (by norm_num)]
  rw [U_eq 6 _ (by norm_num)]
  rw [U_eq 7 _ (by norm_num)]
  rw [U_eq 8 _ (by norm_num)]
  rw [U_eq 9 _ (by norm_num)]
  rw [show Nat.divisors 1 = {1} from by decide]
  rw [show Nat.divisors 2 = {1, 2} from by decide]
  rw [show Nat.divisors 3 = {1, 3} from by decide]
  rw [show Nat.divisors 4 = {1, 2, 4} from by decide]
  rw [show Nat.divisors 5 = {1, 5} from by decide]
  rw [show Nat.divisors 6 = {1, 2, 3, 6} from by decide]
  rw [show Nat.divisors 7 = {1, 7} from by decide]
  rw [show Nat.divisors 8 = {1, 2, 4, 8} from by decide]
  rw [show Nat.divisors 9 = {1, 3, 9} from by decide]
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton, OfNat.one_ne_ofNat, not_false_eq_true, Nat.reduceEqDiff, or_self]
  rw [inst_1_1 n]
  rw [inst_2_1 n]
  rw [inst_2_2 n]
  rw [inst_3_1 n]
  rw [inst_3_3 n]
  rw [inst_4_1 n]
  rw [inst_4_2 n]
  rw [inst_4_4 n]
  rw [inst_5_1 n]
  rw [inst_5_5 n]
  rw [inst_6_1 n]
  rw [inst_6_2 n]
  rw [inst_6_3 n]
  rw [inst_6_6 n]
  rw [inst_7_1 n]
  rw [inst_7_7 n]
  rw [inst_8_1 n]
  rw [inst_8_2 n]
  rw [inst_8_4 n]
  rw [inst_8_8 n]
  rw [inst_9_1 n]
  rw [inst_9_3 n]
  rw [inst_9_9 n]
  rw [T101]
  push_cast
  ring

theorem hN_1_9_1 : ((1 : ℚ⟦X⟧) - X ^ 1) ^ 1 * PowerSeries.mk (T 1 9 1) = C (1 : ℚ) * X ^ 0 := by
  ext n
  by_cases h : 1 * 1 ≤ n
  · rw [coeff_big 1 9 1 n (by norm_num) (by norm_num) h]
    simp [coeff_C_mul, coeff_X_pow, coeff_X, coeff_C, show n ≠ 0 by omega]
  · push Not at h
    rw [coeff_gen]
    interval_cases n <;> simp [Finset.sum_range_succ, T, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C] <;> norm_num [Nat.choose_eq_descFactorial_div_factorial, Nat.descFactorial_succ, Nat.factorial]

theorem hN_1_8_2 : ((1 : ℚ⟦X⟧) - X ^ 1) ^ 2 * PowerSeries.mk (T 1 8 2) = C (1 : ℚ) * X ^ 0 + C (7 : ℚ) * X ^ 1 := by
  ext n
  by_cases h : 1 * 2 ≤ n
  · rw [coeff_big 1 8 2 n (by norm_num) (by norm_num) h]
    simp [coeff_C_mul, coeff_X_pow, coeff_X, coeff_C, show n ≠ 0 by omega, show n ≠ 1 by omega]
  · push Not at h
    rw [coeff_gen]
    interval_cases n <;> simp [Finset.sum_range_succ, T, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C] <;> norm_num [Nat.choose_eq_descFactorial_div_factorial, Nat.descFactorial_succ, Nat.factorial]

theorem hN_1_4_1 : ((1 : ℚ⟦X⟧) - X ^ 1) ^ 1 * PowerSeries.mk (T 1 4 1) = C (1 : ℚ) * X ^ 0 := by
  ext n
  by_cases h : 1 * 1 ≤ n
  · rw [coeff_big 1 4 1 n (by norm_num) (by norm_num) h]
    simp [coeff_C_mul, coeff_X_pow, coeff_X, coeff_C, show n ≠ 0 by omega]
  · push Not at h
    rw [coeff_gen]
    interval_cases n <;> simp [Finset.sum_range_succ, T, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C] <;> norm_num [Nat.choose_eq_descFactorial_div_factorial, Nat.descFactorial_succ, Nat.factorial]

theorem hN_1_7_3 : ((1 : ℚ⟦X⟧) - X ^ 1) ^ 3 * PowerSeries.mk (T 1 7 3) = C (1 : ℚ) * X ^ 0 + C (33 : ℚ) * X ^ 1 + C (15 : ℚ) * X ^ 2 := by
  ext n
  by_cases h : 1 * 3 ≤ n
  · rw [coeff_big 1 7 3 n (by norm_num) (by norm_num) h]
    simp [coeff_C_mul, coeff_X_pow, coeff_X, coeff_C, show n ≠ 0 by omega, show n ≠ 1 by omega, show n ≠ 2 by omega]
  · push Not at h
    rw [coeff_gen]
    interval_cases n <;> simp [Finset.sum_range_succ, T, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C] <;> norm_num [Nat.choose_eq_descFactorial_div_factorial, Nat.descFactorial_succ, Nat.factorial]

theorem hN_3_7_1 : ((1 : ℚ⟦X⟧) - X ^ 3) ^ 1 * PowerSeries.mk (T 3 7 1) = C (1 : ℚ) * X ^ 0 := by
  ext n
  by_cases h : 3 * 1 ≤ n
  · rw [coeff_big 3 7 1 n (by norm_num) (by norm_num) h]
    simp [coeff_C_mul, coeff_X_pow, coeff_X, coeff_C, show n ≠ 0 by omega, show n ≠ 1 by omega, show n ≠ 2 by omega]
  · push Not at h
    rw [coeff_gen]
    interval_cases n <;> simp [Finset.sum_range_succ, T, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C] <;> norm_num [Nat.choose_eq_descFactorial_div_factorial, Nat.descFactorial_succ, Nat.factorial]

theorem hN_1_6_4 : ((1 : ℚ⟦X⟧) - X ^ 1) ^ 4 * PowerSeries.mk (T 1 6 4) = C (1 : ℚ) * X ^ 0 + C (80 : ℚ) * X ^ 1 + C (125 : ℚ) * X ^ 2 + C (10 : ℚ) * X ^ 3 := by
  ext n
  by_cases h : 1 * 4 ≤ n
  · rw [coeff_big 1 6 4 n (by norm_num) (by norm_num) h]
    simp [coeff_C_mul, coeff_X_pow, coeff_X, coeff_C, show n ≠ 0 by omega, show n ≠ 1 by omega, show n ≠ 2 by omega, show n ≠ 3 by omega]
  · push Not at h
    rw [coeff_gen]
    interval_cases n <;> simp [Finset.sum_range_succ, T, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C] <;> norm_num [Nat.choose_eq_descFactorial_div_factorial, Nat.descFactorial_succ, Nat.factorial]

theorem hN_1_3_2 : ((1 : ℚ⟦X⟧) - X ^ 1) ^ 2 * PowerSeries.mk (T 1 3 2) = C (1 : ℚ) * X ^ 0 + C (2 : ℚ) * X ^ 1 := by
  ext n
  by_cases h : 1 * 2 ≤ n
  · rw [coeff_big 1 3 2 n (by norm_num) (by norm_num) h]
    simp [coeff_C_mul, coeff_X_pow, coeff_X, coeff_C, show n ≠ 0 by omega, show n ≠ 1 by omega]
  · push Not at h
    rw [coeff_gen]
    interval_cases n <;> simp [Finset.sum_range_succ, T, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C] <;> norm_num [Nat.choose_eq_descFactorial_div_factorial, Nat.descFactorial_succ, Nat.factorial]

theorem hN_2_3_1 : ((1 : ℚ⟦X⟧) - X ^ 2) ^ 1 * PowerSeries.mk (T 2 3 1) = C (1 : ℚ) * X ^ 0 := by
  ext n
  by_cases h : 2 * 1 ≤ n
  · rw [coeff_big 2 3 1 n (by norm_num) (by norm_num) h]
    simp [coeff_C_mul, coeff_X_pow, coeff_X, coeff_C, show n ≠ 0 by omega, show n ≠ 1 by omega]
  · push Not at h
    rw [coeff_gen]
    interval_cases n <;> simp [Finset.sum_range_succ, T, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C] <;> norm_num [Nat.choose_eq_descFactorial_div_factorial, Nat.descFactorial_succ, Nat.factorial]

theorem hN_1_5_5 : ((1 : ℚ⟦X⟧) - X ^ 1) ^ 5 * PowerSeries.mk (T 1 5 5) = C (1 : ℚ) * X ^ 0 + C (121 : ℚ) * X ^ 1 + C (381 : ℚ) * X ^ 2 + C (121 : ℚ) * X ^ 3 + C (1 : ℚ) * X ^ 4 := by
  ext n
  by_cases h : 1 * 5 ≤ n
  · rw [coeff_big 1 5 5 n (by norm_num) (by norm_num) h]
    simp [coeff_C_mul, coeff_X_pow, coeff_X, coeff_C, show n ≠ 0 by omega, show n ≠ 1 by omega, show n ≠ 2 by omega, show n ≠ 3 by omega, show n ≠ 4 by omega]
  · push Not at h
    rw [coeff_gen]
    interval_cases n <;> simp [Finset.sum_range_succ, T, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C] <;> norm_num [Nat.choose_eq_descFactorial_div_factorial, Nat.descFactorial_succ, Nat.factorial]

theorem hN_1_1_1 : ((1 : ℚ⟦X⟧) - X ^ 1) ^ 1 * PowerSeries.mk (T 1 1 1) = C (1 : ℚ) * X ^ 0 := by
  ext n
  by_cases h : 1 * 1 ≤ n
  · rw [coeff_big 1 1 1 n (by norm_num) (by norm_num) h]
    simp [coeff_C_mul, coeff_X_pow, coeff_X, coeff_C, show n ≠ 0 by omega]
  · push Not at h
    rw [coeff_gen]
    interval_cases n <;> simp [Finset.sum_range_succ, T, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C] <;> norm_num [Nat.choose_eq_descFactorial_div_factorial, Nat.descFactorial_succ, Nat.factorial]

theorem hN_1_4_6 : ((1 : ℚ⟦X⟧) - X ^ 1) ^ 6 * PowerSeries.mk (T 1 4 6) = C (1 : ℚ) * X ^ 0 + C (120 : ℚ) * X ^ 1 + C (546 : ℚ) * X ^ 2 + C (336 : ℚ) * X ^ 3 + C (21 : ℚ) * X ^ 4 := by
  ext n
  by_cases h : 1 * 6 ≤ n
  · rw [coeff_big 1 4 6 n (by norm_num) (by norm_num) h]
    simp [coeff_C_mul, coeff_X_pow, coeff_X, coeff_C, show n ≠ 0 by omega, show n ≠ 1 by omega, show n ≠ 2 by omega, show n ≠ 3 by omega, show n ≠ 4 by omega, show n ≠ 5 by omega]
  · push Not at h
    rw [coeff_gen]
    interval_cases n <;> simp [Finset.sum_range_succ, T, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C] <;> norm_num [Nat.choose_eq_descFactorial_div_factorial, Nat.descFactorial_succ, Nat.factorial]

theorem hN_1_2_3 : ((1 : ℚ⟦X⟧) - X ^ 1) ^ 3 * PowerSeries.mk (T 1 2 3) = C (1 : ℚ) * X ^ 0 + C (3 : ℚ) * X ^ 1 := by
  ext n
  by_cases h : 1 * 3 ≤ n
  · rw [coeff_big 1 2 3 n (by norm_num) (by norm_num) h]
    simp [coeff_C_mul, coeff_X_pow, coeff_X, coeff_C, show n ≠ 0 by omega, show n ≠ 1 by omega, show n ≠ 2 by omega]
  · push Not at h
    rw [coeff_gen]
    interval_cases n <;> simp [Finset.sum_range_succ, T, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C] <;> norm_num [Nat.choose_eq_descFactorial_div_factorial, Nat.descFactorial_succ, Nat.factorial]

theorem hN_3_4_2 : ((1 : ℚ⟦X⟧) - X ^ 3) ^ 2 * PowerSeries.mk (T 3 4 2) = C (1 : ℚ) * X ^ 0 + C (3 : ℚ) * X ^ 3 := by
  ext n
  by_cases h : 3 * 2 ≤ n
  · rw [coeff_big 3 4 2 n (by norm_num) (by norm_num) h]
    simp [coeff_C_mul, coeff_X_pow, coeff_X, coeff_C, show n ≠ 0 by omega, show n ≠ 1 by omega, show n ≠ 2 by omega, show n ≠ 3 by omega, show n ≠ 4 by omega, show n ≠ 5 by omega]
  · push Not at h
    rw [coeff_gen]
    interval_cases n <;> simp [Finset.sum_range_succ, T, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C] <;> norm_num [Nat.choose_eq_descFactorial_div_factorial, Nat.descFactorial_succ, Nat.factorial]

theorem hN_3_2_1 : ((1 : ℚ⟦X⟧) - X ^ 3) ^ 1 * PowerSeries.mk (T 3 2 1) = C (1 : ℚ) * X ^ 0 := by
  ext n
  by_cases h : 3 * 1 ≤ n
  · rw [coeff_big 3 2 1 n (by norm_num) (by norm_num) h]
    simp [coeff_C_mul, coeff_X_pow, coeff_X, coeff_C, show n ≠ 0 by omega, show n ≠ 1 by omega, show n ≠ 2 by omega]
  · push Not at h
    rw [coeff_gen]
    interval_cases n <;> simp [Finset.sum_range_succ, T, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C] <;> norm_num [Nat.choose_eq_descFactorial_div_factorial, Nat.descFactorial_succ, Nat.factorial]

theorem hN_1_3_7 : ((1 : ℚ⟦X⟧) - X ^ 1) ^ 7 * PowerSeries.mk (T 1 3 7) = C (1 : ℚ) * X ^ 0 + C (77 : ℚ) * X ^ 1 + C (357 : ℚ) * X ^ 2 + C (266 : ℚ) * X ^ 3 + C (28 : ℚ) * X ^ 4 := by
  ext n
  by_cases h : 1 * 7 ≤ n
  · rw [coeff_big 1 3 7 n (by norm_num) (by norm_num) h]
    simp [coeff_C_mul, coeff_X_pow, coeff_X, coeff_C, show n ≠ 0 by omega, show n ≠ 1 by omega, show n ≠ 2 by omega, show n ≠ 3 by omega, show n ≠ 4 by omega, show n ≠ 5 by omega, show n ≠ 6 by omega]
  · push Not at h
    rw [coeff_gen]
    interval_cases n <;> simp [Finset.sum_range_succ, T, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C] <;> norm_num [Nat.choose_eq_descFactorial_div_factorial, Nat.descFactorial_succ, Nat.factorial]

theorem hN_7_3_1 : ((1 : ℚ⟦X⟧) - X ^ 7) ^ 1 * PowerSeries.mk (T 7 3 1) = C (1 : ℚ) * X ^ 0 := by
  ext n
  by_cases h : 7 * 1 ≤ n
  · rw [coeff_big 7 3 1 n (by norm_num) (by norm_num) h]
    simp [coeff_C_mul, coeff_X_pow, coeff_X, coeff_C, show n ≠ 0 by omega, show n ≠ 1 by omega, show n ≠ 2 by omega, show n ≠ 3 by omega, show n ≠ 4 by omega, show n ≠ 5 by omega, show n ≠ 6 by omega]
  · push Not at h
    rw [coeff_gen]
    interval_cases n <;> simp [Finset.sum_range_succ, T, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C] <;> norm_num [Nat.choose_eq_descFactorial_div_factorial, Nat.descFactorial_succ, Nat.factorial]

theorem hN_1_2_8 : ((1 : ℚ⟦X⟧) - X ^ 1) ^ 8 * PowerSeries.mk (T 1 2 8) = C (1 : ℚ) * X ^ 0 + C (28 : ℚ) * X ^ 1 + C (70 : ℚ) * X ^ 2 + C (28 : ℚ) * X ^ 3 + C (1 : ℚ) * X ^ 4 := by
  ext n
  by_cases h : 1 * 8 ≤ n
  · rw [coeff_big 1 2 8 n (by norm_num) (by norm_num) h]
    simp [coeff_C_mul, coeff_X_pow, coeff_X, coeff_C, show n ≠ 0 by omega, show n ≠ 1 by omega, show n ≠ 2 by omega, show n ≠ 3 by omega, show n ≠ 4 by omega, show n ≠ 5 by omega, show n ≠ 6 by omega, show n ≠ 7 by omega]
  · push Not at h
    rw [coeff_gen]
    interval_cases n <;> simp [Finset.sum_range_succ, T, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C] <;> norm_num [Nat.choose_eq_descFactorial_div_factorial, Nat.descFactorial_succ, Nat.factorial]

theorem hN_1_1_4 : ((1 : ℚ⟦X⟧) - X ^ 1) ^ 4 * PowerSeries.mk (T 1 1 4) = C (1 : ℚ) * X ^ 0 := by
  ext n
  by_cases h : 1 * 4 ≤ n
  · rw [coeff_big 1 1 4 n (by norm_num) (by norm_num) h]
    simp [coeff_C_mul, coeff_X_pow, coeff_X, coeff_C, show n ≠ 0 by omega, show n ≠ 1 by omega, show n ≠ 2 by omega, show n ≠ 3 by omega]
  · push Not at h
    rw [coeff_gen]
    interval_cases n <;> simp [Finset.sum_range_succ, T, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C] <;> norm_num [Nat.choose_eq_descFactorial_div_factorial, Nat.descFactorial_succ, Nat.factorial]

theorem hN_2_1_2 : ((1 : ℚ⟦X⟧) - X ^ 2) ^ 2 * PowerSeries.mk (T 2 1 2) = C (1 : ℚ) * X ^ 0 := by
  ext n
  by_cases h : 2 * 2 ≤ n
  · rw [coeff_big 2 1 2 n (by norm_num) (by norm_num) h]
    simp [coeff_C_mul, coeff_X_pow, coeff_X, coeff_C, show n ≠ 0 by omega, show n ≠ 1 by omega, show n ≠ 2 by omega, show n ≠ 3 by omega]
  · push Not at h
    rw [coeff_gen]
    interval_cases n <;> simp [Finset.sum_range_succ, T, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C] <;> norm_num [Nat.choose_eq_descFactorial_div_factorial, Nat.descFactorial_succ, Nat.factorial]

theorem hN_4_1_1 : ((1 : ℚ⟦X⟧) - X ^ 4) ^ 1 * PowerSeries.mk (T 4 1 1) = C (1 : ℚ) * X ^ 0 := by
  ext n
  by_cases h : 4 * 1 ≤ n
  · rw [coeff_big 4 1 1 n (by norm_num) (by norm_num) h]
    simp [coeff_C_mul, coeff_X_pow, coeff_X, coeff_C, show n ≠ 0 by omega, show n ≠ 1 by omega, show n ≠ 2 by omega, show n ≠ 3 by omega]
  · push Not at h
    rw [coeff_gen]
    interval_cases n <;> simp [Finset.sum_range_succ, T, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C] <;> norm_num [Nat.choose_eq_descFactorial_div_factorial, Nat.descFactorial_succ, Nat.factorial]

theorem hN_1_1_9 : ((1 : ℚ⟦X⟧) - X ^ 1) ^ 9 * PowerSeries.mk (T 1 1 9) = C (1 : ℚ) * X ^ 0 := by
  ext n
  by_cases h : 1 * 9 ≤ n
  · rw [coeff_big 1 1 9 n (by norm_num) (by norm_num) h]
    simp [coeff_C_mul, coeff_X_pow, coeff_X, coeff_C, show n ≠ 0 by omega, show n ≠ 1 by omega, show n ≠ 2 by omega, show n ≠ 3 by omega, show n ≠ 4 by omega, show n ≠ 5 by omega, show n ≠ 6 by omega, show n ≠ 7 by omega, show n ≠ 8 by omega]
  · push Not at h
    rw [coeff_gen]
    interval_cases n <;> simp [Finset.sum_range_succ, T, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C] <;> norm_num [Nat.choose_eq_descFactorial_div_factorial, Nat.descFactorial_succ, Nat.factorial]

theorem hN_3_1_3 : ((1 : ℚ⟦X⟧) - X ^ 3) ^ 3 * PowerSeries.mk (T 3 1 3) = C (1 : ℚ) * X ^ 0 := by
  ext n
  by_cases h : 3 * 3 ≤ n
  · rw [coeff_big 3 1 3 n (by norm_num) (by norm_num) h]
    simp [coeff_C_mul, coeff_X_pow, coeff_X, coeff_C, show n ≠ 0 by omega, show n ≠ 1 by omega, show n ≠ 2 by omega, show n ≠ 3 by omega, show n ≠ 4 by omega, show n ≠ 5 by omega, show n ≠ 6 by omega, show n ≠ 7 by omega, show n ≠ 8 by omega]
  · push Not at h
    rw [coeff_gen]
    interval_cases n <;> simp [Finset.sum_range_succ, T, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C] <;> norm_num [Nat.choose_eq_descFactorial_div_factorial, Nat.descFactorial_succ, Nat.factorial]

theorem hN_9_1_1 : ((1 : ℚ⟦X⟧) - X ^ 9) ^ 1 * PowerSeries.mk (T 9 1 1) = C (1 : ℚ) * X ^ 0 := by
  ext n
  by_cases h : 9 * 1 ≤ n
  · rw [coeff_big 9 1 1 n (by norm_num) (by norm_num) h]
    simp [coeff_C_mul, coeff_X_pow, coeff_X, coeff_C, show n ≠ 0 by omega, show n ≠ 1 by omega, show n ≠ 2 by omega, show n ≠ 3 by omega, show n ≠ 4 by omega, show n ≠ 5 by omega, show n ≠ 6 by omega, show n ≠ 7 by omega, show n ≠ 8 by omega]
  · push Not at h
    rw [coeff_gen]
    interval_cases n <;> simp [Finset.sum_range_succ, T, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C] <;> norm_num [Nat.choose_eq_descFactorial_div_factorial, Nat.descFactorial_succ, Nat.factorial]

theorem hN_1_0_1 : ((1 : ℚ⟦X⟧) - X ^ 1) ^ 1 * PowerSeries.mk (T 1 0 1) = C (1 : ℚ) * X ^ 0 := by
  ext n
  by_cases h : 1 * 1 ≤ n
  · rw [coeff_big 1 0 1 n (by norm_num) (by norm_num) h]
    simp [coeff_C_mul, coeff_X_pow, coeff_X, coeff_C, show n ≠ 0 by omega]
  · push Not at h
    rw [coeff_gen]
    interval_cases n <;> simp [Finset.sum_range_succ, T, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C] <;> norm_num [Nat.choose_eq_descFactorial_div_factorial, Nat.descFactorial_succ, Nat.factorial]

theorem hQ_1_9_1 : ((1 - X) ^ 9 * (1 + X) ^ 2 * (1 + X ^ 2) * (1 + X + X ^ 2) ^ 3 * (1 + X ^ 3 + X ^ 6) * (1 + X + X ^ 2 + X ^ 3 + X ^ 4 + X ^ 5 + X ^ 6) : ℚ⟦X⟧) = ((1 : ℚ⟦X⟧) - X ^ 1) ^ 1 * ((1) * X ^ 0 + (-2) * X ^ 1 + (2) * X ^ 4 + (2) * X ^ 5 + (-3) * X ^ 6 + (-1) * X ^ 7 + (-1) * X ^ 8 + (1) * X ^ 9 + (4) * X ^ 10 + (-2) * X ^ 11 + (-2) * X ^ 12 + (-1) * X ^ 13 + (-1) * X ^ 14 + (6) * X ^ 15 + (-1) * X ^ 16 + (-1) * X ^ 17 + (-2) * X ^ 18 + (-2) * X ^ 19 + (4) * X ^ 20 + (1) * X ^ 21 + (-1) * X ^ 22 + (-1) * X ^ 23 + (-3) * X ^ 24 + (2) * X ^ 25 + (2) * X ^ 26 + (-2) * X ^ 29 + (1) * X ^ 30) := by
  ring

theorem hQ_1_8_2 : ((1 - X) ^ 9 * (1 + X) ^ 2 * (1 + X ^ 2) * (1 + X + X ^ 2) ^ 3 * (1 + X ^ 3 + X ^ 6) * (1 + X + X ^ 2 + X ^ 3 + X ^ 4 + X ^ 5 + X ^ 6) : ℚ⟦X⟧) = ((1 : ℚ⟦X⟧) - X ^ 1) ^ 2 * ((1) * X ^ 0 + (-1) * X ^ 1 + (-1) * X ^ 2 + (-1) * X ^ 3 + (1) * X ^ 4 + (3) * X ^ 5 + (-1) * X ^ 7 + (-2) * X ^ 8 + (-1) * X ^ 9 + (3) * X ^ 10 + (1) * X ^ 11 + (-1) * X ^ 12 + (-2) * X ^ 13 + (-3) * X ^ 14 + (3) * X ^ 15 + (2) * X ^ 16 + (1) * X ^ 17 + (-1) * X ^ 18 + (-3) * X ^ 19 + (1) * X ^ 20 + (2) * X ^ 21 + (1) * X ^ 22 + (-3) * X ^ 24 + (-1) * X ^ 25 + (1) * X ^ 26 + (1) * X ^ 27 + (1) * X ^ 28 + (-1) * X ^ 29) := by
  ring

theorem hQ_1_4_1 : ((1 - X) ^ 9 * (1 + X) ^ 2 * (1 + X ^ 2) * (1 + X + X ^ 2) ^ 3 * (1 + X ^ 3 + X ^ 6) * (1 + X + X ^ 2 + X ^ 3 + X ^ 4 + X ^ 5 + X ^ 6) : ℚ⟦X⟧) = ((1 : ℚ⟦X⟧) - X ^ 1) ^ 1 * ((1) * X ^ 0 + (-2) * X ^ 1 + (2) * X ^ 4 + (2) * X ^ 5 + (-3) * X ^ 6 + (-1) * X ^ 7 + (-1) * X ^ 8 + (1) * X ^ 9 + (4) * X ^ 10 + (-2) * X ^ 11 + (-2) * X ^ 12 + (-1) * X ^ 13 + (-1) * X ^ 14 + (6) * X ^ 15 + (-1) * X ^ 16 + (-1) * X ^ 17 + (-2) * X ^ 18 + (-2) * X ^ 19 + (4) * X ^ 20 + (1) * X ^ 21 + (-1) * X ^ 22 + (-1) * X ^ 23 + (-3) * X ^ 24 + (2) * X ^ 25 + (2) * X ^ 26 + (-2) * X ^ 29 + (1) * X ^ 30) := by
  ring

theorem hQ_1_7_3 : ((1 - X) ^ 9 * (1 + X) ^ 2 * (1 + X ^ 2) * (1 + X + X ^ 2) ^ 3 * (1 + X ^ 3 + X ^ 6) * (1 + X + X ^ 2 + X ^ 3 + X ^ 4 + X ^ 5 + X ^ 6) : ℚ⟦X⟧) = ((1 : ℚ⟦X⟧) - X ^ 1) ^ 3 * ((1) * X ^ 0 + (-1) * X ^ 2 + (-2) * X ^ 3 + (-1) * X ^ 4 + (2) * X ^ 5 + (2) * X ^ 6 + (1) * X ^ 7 + (-1) * X ^ 8 + (-2) * X ^ 9 + (1) * X ^ 10 + (2) * X ^ 11 + (1) * X ^ 12 + (-1) * X ^ 13 + (-4) * X ^ 14 + (-1) * X ^ 15 + (1) * X ^ 16 + (2) * X ^ 17 + (1) * X ^ 18 + (-2) * X ^ 19 + (-1) * X ^ 20 + (1) * X ^ 21 + (2) * X ^ 22 + (2) * X ^ 23 + (-1) * X ^ 24 + (-2) * X ^ 25 + (-1) * X ^ 26 + (1) * X ^ 28) := by
  ring

theorem hQ_3_7_1 : ((1 - X) ^ 9 * (1 + X) ^ 2 * (1 + X ^ 2) * (1 + X + X ^ 2) ^ 3 * (1 + X ^ 3 + X ^ 6) * (1 + X + X ^ 2 + X ^ 3 + X ^ 4 + X ^ 5 + X ^ 6) : ℚ⟦X⟧) = ((1 : ℚ⟦X⟧) - X ^ 3) ^ 1 * ((1) * X ^ 0 + (-3) * X ^ 1 + (2) * X ^ 2 + (1) * X ^ 3 + (-1) * X ^ 4 + (2) * X ^ 5 + (-4) * X ^ 6 + (1) * X ^ 7 + (2) * X ^ 8 + (-2) * X ^ 9 + (4) * X ^ 10 + (-4) * X ^ 11 + (-2) * X ^ 12 + (5) * X ^ 13 + (-4) * X ^ 14 + (5) * X ^ 15 + (-2) * X ^ 16 + (-4) * X ^ 17 + (4) * X ^ 18 + (-2) * X ^ 19 + (2) * X ^ 20 + (1) * X ^ 21 + (-4) * X ^ 22 + (2) * X ^ 23 + (-1) * X ^ 24 + (1) * X ^ 25 + (2) * X ^ 26 + (-3) * X ^ 27 + (1) * X ^ 28) := by
  ring

theorem hQ_1_6_4 : ((1 - X) ^ 9 * (1 + X) ^ 2 * (1 + X ^ 2) * (1 + X + X ^ 2) ^ 3 * (1 + X ^ 3 + X ^ 6) * (1 + X + X ^ 2 + X ^ 3 + X ^ 4 + X ^ 5 + X ^ 6) : ℚ⟦X⟧) = ((1 : ℚ⟦X⟧) - X ^ 1) ^ 4 * ((1) * X ^ 0 + (1) * X ^ 1 + (-2) * X ^ 3 + (-3) * X ^ 4 + (-1) * X ^ 5 + (1) * X ^ 6 + (2) * X ^ 7 + (1) * X ^ 8 + (-1) * X ^ 9 + (2) * X ^ 11 + (3) * X ^ 12 + (2) * X ^ 13 + (-2) * X ^ 14 + (-3) * X ^ 15 + (-2) * X ^ 16 + (1) * X ^ 18 + (-1) * X ^ 19 + (-2) * X ^ 20 + (-1) * X ^ 21 + (1) * X ^ 22 + (3) * X ^ 23 + (2) * X ^ 24 + (-1) * X ^ 26 + (-1) * X ^ 27) := by
  ring

theorem hQ_1_3_2 : ((1 - X) ^ 9 * (1 + X) ^ 2 * (1 + X ^ 2) * (1 + X + X ^ 2) ^ 3 * (1 + X ^ 3 + X ^ 6) * (1 + X + X ^ 2 + X ^ 3 + X ^ 4 + X ^ 5 + X ^ 6) : ℚ⟦X⟧) = ((1 : ℚ⟦X⟧) - X ^ 1) ^ 2 * ((1) * X ^ 0 + (-1) * X ^ 1 + (-1) * X ^ 2 + (-1) * X ^ 3 + (1) * X ^ 4 + (3) * X ^ 5 + (-1) * X ^ 7 + (-2) * X ^ 8 + (-1) * X ^ 9 + (3) * X ^ 10 + (1) * X ^ 11 + (-1) * X ^ 12 + (-2) * X ^ 13 + (-3) * X ^ 14 + (3) * X ^ 15 + (2) * X ^ 16 + (1) * X ^ 17 + (-1) * X ^ 18 + (-3) * X ^ 19 + (1) * X ^ 20 + (2) * X ^ 21 + (1) * X ^ 22 + (-3) * X ^ 24 + (-1) * X ^ 25 + (1) * X ^ 26 + (1) * X ^ 27 + (1) * X ^ 28 + (-1) * X ^ 29) := by
  ring

theorem hQ_2_3_1 : ((1 - X) ^ 9 * (1 + X) ^ 2 * (1 + X ^ 2) * (1 + X + X ^ 2) ^ 3 * (1 + X ^ 3 + X ^ 6) * (1 + X + X ^ 2 + X ^ 3 + X ^ 4 + X ^ 5 + X ^ 6) : ℚ⟦X⟧) = ((1 : ℚ⟦X⟧) - X ^ 2) ^ 1 * ((1) * X ^ 0 + (-3) * X ^ 1 + (3) * X ^ 2 + (-3) * X ^ 3 + (5) * X ^ 4 + (-3) * X ^ 5 + (-1) * X ^ 7 + (1) * X ^ 9 + (3) * X ^ 10 + (-5) * X ^ 11 + (3) * X ^ 12 + (-4) * X ^ 13 + (3) * X ^ 14 + (3) * X ^ 15 + (-4) * X ^ 16 + (3) * X ^ 17 + (-5) * X ^ 18 + (3) * X ^ 19 + (1) * X ^ 20 + (-1) * X ^ 22 + (-3) * X ^ 24 + (5) * X ^ 25 + (-3) * X ^ 26 + (3) * X ^ 27 + (-3) * X ^ 28 + (1) * X ^ 29) := by
  ring

theorem hQ_1_5_5 : ((1 - X) ^ 9 * (1 + X) ^ 2 * (1 + X ^ 2) * (1 + X + X ^ 2) ^ 3 * (1 + X ^ 3 + X ^ 6) * (1 + X + X ^ 2 + X ^ 3 + X ^ 4 + X ^ 5 + X ^ 6) : ℚ⟦X⟧) = ((1 : ℚ⟦X⟧) - X ^ 1) ^ 5 * ((1) * X ^ 0 + (2) * X ^ 1 + (2) * X ^ 2 + (-3) * X ^ 4 + (-4) * X ^ 5 + (-3) * X ^ 6 + (-1) * X ^ 7 + (-1) * X ^ 9 + (-1) * X ^ 10 + (1) * X ^ 11 + (4) * X ^ 12 + (6) * X ^ 13 + (4) * X ^ 14 + (1) * X ^ 15 + (-1) * X ^ 16 + (-1) * X ^ 17 + (-1) * X ^ 19 + (-3) * X ^ 20 + (-4) * X ^ 21 + (-3) * X ^ 22 + (2) * X ^ 24 + (2) * X ^ 25 + (1) * X ^ 26) := by
  ring

theorem hQ_1_1_1 : ((1 - X) ^ 9 * (1 + X) ^ 2 * (1 + X ^ 2) * (1 + X + X ^ 2) ^ 3 * (1 + X ^ 3 + X ^ 6) * (1 + X + X ^ 2 + X ^ 3 + X ^ 4 + X ^ 5 + X ^ 6) : ℚ⟦X⟧) = ((1 : ℚ⟦X⟧) - X ^ 1) ^ 1 * ((1) * X ^ 0 + (-2) * X ^ 1 + (2) * X ^ 4 + (2) * X ^ 5 + (-3) * X ^ 6 + (-1) * X ^ 7 + (-1) * X ^ 8 + (1) * X ^ 9 + (4) * X ^ 10 + (-2) * X ^ 11 + (-2) * X ^ 12 + (-1) * X ^ 13 + (-1) * X ^ 14 + (6) * X ^ 15 + (-1) * X ^ 16 + (-1) * X ^ 17 + (-2) * X ^ 18 + (-2) * X ^ 19 + (4) * X ^ 20 + (1) * X ^ 21 + (-1) * X ^ 22 + (-1) * X ^ 23 + (-3) * X ^ 24 + (2) * X ^ 25 + (2) * X ^ 26 + (-2) * X ^ 29 + (1) * X ^ 30) := by
  ring

theorem hQ_1_4_6 : ((1 - X) ^ 9 * (1 + X) ^ 2 * (1 + X ^ 2) * (1 + X + X ^ 2) ^ 3 * (1 + X ^ 3 + X ^ 6) * (1 + X + X ^ 2 + X ^ 3 + X ^ 4 + X ^ 5 + X ^ 6) : ℚ⟦X⟧) = ((1 : ℚ⟦X⟧) - X ^ 1) ^ 6 * ((1) * X ^ 0 + (3) * X ^ 1 + (5) * X ^ 2 + (5) * X ^ 3 + (2) * X ^ 4 + (-2) * X ^ 5 + (-5) * X ^ 6 + (-6) * X ^ 7 + (-6) * X ^ 8 + (-7) * X ^ 9 + (-8) * X ^ 10 + (-7) * X ^ 11 + (-3) * X ^ 12 + (3) * X ^ 13 + (7) * X ^ 14 + (8) * X ^ 15 + (7) * X ^ 16 + (6) * X ^ 17 + (6) * X ^ 18 + (5) * X ^ 19 + (2) * X ^ 20 + (-2) * X ^ 21 + (-5) * X ^ 22 + (-5) * X ^ 23 + (-3) * X ^ 24 + (-1) * X ^ 25) := by
  ring

theorem hQ_1_2_3 : ((1 - X) ^ 9 * (1 + X) ^ 2 * (1 + X ^ 2) * (1 + X + X ^ 2) ^ 3 * (1 + X ^ 3 + X ^ 6) * (1 + X + X ^ 2 + X ^ 3 + X ^ 4 + X ^ 5 + X ^ 6) : ℚ⟦X⟧) = ((1 : ℚ⟦X⟧) - X ^ 1) ^ 3 * ((1) * X ^ 0 + (-1) * X ^ 2 + (-2) * X ^ 3 + (-1) * X ^ 4 + (2) * X ^ 5 + (2) * X ^ 6 + (1) * X ^ 7 + (-1) * X ^ 8 + (-2) * X ^ 9 + (1) * X ^ 10 + (2) * X ^ 11 + (1) * X ^ 12 + (-1) * X ^ 13 + (-4) * X ^ 14 + (-1) * X ^ 15 + (1) * X ^ 16 + (2) * X ^ 17 + (1) * X ^ 18 + (-2) * X ^ 19 + (-1) * X ^ 20 + (1) * X ^ 21 + (2) * X ^ 22 + (2) * X ^ 23 + (-1) * X ^ 24 + (-2) * X ^ 25 + (-1) * X ^ 26 + (1) * X ^ 28) := by
  ring

theorem hQ_3_4_2 : ((1 - X) ^ 9 * (1 + X) ^ 2 * (1 + X ^ 2) * (1 + X + X ^ 2) ^ 3 * (1 + X ^ 3 + X ^ 6) * (1 + X + X ^ 2 + X ^ 3 + X ^ 4 + X ^ 5 + X ^ 6) : ℚ⟦X⟧) = ((1 : ℚ⟦X⟧) - X ^ 3) ^ 2 * ((1) * X ^ 0 + (-3) * X ^ 1 + (2) * X ^ 2 + (2) * X ^ 3 + (-4) * X ^ 4 + (4) * X ^ 5 + (-2) * X ^ 6 + (-3) * X ^ 7 + (6) * X ^ 8 + (-4) * X ^ 9 + (1) * X ^ 10 + (2) * X ^ 11 + (-6) * X ^ 12 + (6) * X ^ 13 + (-2) * X ^ 14 + (-1) * X ^ 15 + (4) * X ^ 16 + (-6) * X ^ 17 + (3) * X ^ 18 + (2) * X ^ 19 + (-4) * X ^ 20 + (4) * X ^ 21 + (-2) * X ^ 22 + (-2) * X ^ 23 + (3) * X ^ 24 + (-1) * X ^ 25) := by
  ring

theorem hQ_3_2_1 : ((1 - X) ^ 9 * (1 + X) ^ 2 * (1 + X ^ 2) * (1 + X + X ^ 2) ^ 3 * (1 + X ^ 3 + X ^ 6) * (1 + X + X ^ 2 + X ^ 3 + X ^ 4 + X ^ 5 + X ^ 6) : ℚ⟦X⟧) = ((1 : ℚ⟦X⟧) - X ^ 3) ^ 1 * ((1) * X ^ 0 + (-3) * X ^ 1 + (2) * X ^ 2 + (1) * X ^ 3 + (-1) * X ^ 4 + (2) * X ^ 5 + (-4) * X ^ 6 + (1) * X ^ 7 + (2) * X ^ 8 + (-2) * X ^ 9 + (4) * X ^ 10 + (-4) * X ^ 11 + (-2) * X ^ 12 + (5) * X ^ 13 + (-4) * X ^ 14 + (5) * X ^ 15 + (-2) * X ^ 16 + (-4) * X ^ 17 + (4) * X ^ 18 + (-2) * X ^ 19 + (2) * X ^ 20 + (1) * X ^ 21 + (-4) * X ^ 22 + (2) * X ^ 23 + (-1) * X ^ 24 + (1) * X ^ 25 + (2) * X ^ 26 + (-3) * X ^ 27 + (1) * X ^ 28) := by
  ring

theorem hQ_1_3_7 : ((1 - X) ^ 9 * (1 + X) ^ 2 * (1 + X ^ 2) * (1 + X + X ^ 2) ^ 3 * (1 + X ^ 3 + X ^ 6) * (1 + X + X ^ 2 + X ^ 3 + X ^ 4 + X ^ 5 + X ^ 6) : ℚ⟦X⟧) = ((1 : ℚ⟦X⟧) - X ^ 1) ^ 7 * ((1) * X ^ 0 + (4) * X ^ 1 + (9) * X ^ 2 + (14) * X ^ 3 + (16) * X ^ 4 + (14) * X ^ 5 + (9) * X ^ 6 + (3) * X ^ 7 + (-3) * X ^ 8 + (-10) * X ^ 9 + (-18) * X ^ 10 + (-25) * X ^ 11 + (-28) * X ^ 12 + (-25) * X ^ 13 + (-18) * X ^ 14 + (-10) * X ^ 15 + (-3) * X ^ 16 + (3) * X ^ 17 + (9) * X ^ 18 + (14) * X ^ 19 + (16) * X ^ 20 + (14) * X ^ 21 + (9) * X ^ 22 + (4) * X ^ 23 + (1) * X ^ 24) := by
  ring

theorem hQ_7_3_1 : ((1 - X) ^ 9 * (1 + X) ^ 2 * (1 + X ^ 2) * (1 + X + X ^ 2) ^ 3 * (1 + X ^ 3 + X ^ 6) * (1 + X + X ^ 2 + X ^ 3 + X ^ 4 + X ^ 5 + X ^ 6) : ℚ⟦X⟧) = ((1 : ℚ⟦X⟧) - X ^ 7) ^ 1 * ((1) * X ^ 0 + (-3) * X ^ 1 + (2) * X ^ 2 + (2) * X ^ 4 + (-5) * X ^ 6 + (3) * X ^ 7 + (-3) * X ^ 8 + (4) * X ^ 9 + (3) * X ^ 10 + (-4) * X ^ 11 + (-4) * X ^ 13 + (3) * X ^ 14 + (4) * X ^ 15 + (-3) * X ^ 16 + (3) * X ^ 17 + (-5) * X ^ 18 + (2) * X ^ 20 + (2) * X ^ 22 + (-3) * X ^ 23 + (1) * X ^ 24) := by
  ring

theorem hQ_1_2_8 : ((1 - X) ^ 9 * (1 + X) ^ 2 * (1 + X ^ 2) * (1 + X + X ^ 2) ^ 3 * (1 + X ^ 3 + X ^ 6) * (1 + X + X ^ 2 + X ^ 3 + X ^ 4 + X ^ 5 + X ^ 6) : ℚ⟦X⟧) = ((1 : ℚ⟦X⟧) - X ^ 1) ^ 8 * ((1) * X ^ 0 + (5) * X ^ 1 + (14) * X ^ 2 + (28) * X ^ 3 + (44) * X ^ 4 + (58) * X ^ 5 + (67) * X ^ 6 + (70) * X ^ 7 + (67) * X ^ 8 + (57) * X ^ 9 + (39) * X ^ 10 + (14) * X ^ 11 + (-14) * X ^ 12 + (-39) * X ^ 13 + (-57) * X ^ 14 + (-67) * X ^ 15 + (-70) * X ^ 16 + (-67) * X ^ 17 + (-58) * X ^ 18 + (-44) * X ^ 19 + (-28) * X ^ 20 + (-14) * X ^ 21 + (-5) * X ^ 22 + (-1) * X ^ 23) := by
  ring

theorem hQ_1_1_4 : ((1 - X) ^ 9 * (1 + X) ^ 2 * (1 + X ^ 2) * (1 + X + X ^ 2) ^ 3 * (1 + X ^ 3 + X ^ 6) * (1 + X + X ^ 2 + X ^ 3 + X ^ 4 + X ^ 5 + X ^ 6) : ℚ⟦X⟧) = ((1 : ℚ⟦X⟧) - X ^ 1) ^ 4 * ((1) * X ^ 0 + (1) * X ^ 1 + (-2) * X ^ 3 + (-3) * X ^ 4 + (-1) * X ^ 5 + (1) * X ^ 6 + (2) * X ^ 7 + (1) * X ^ 8 + (-1) * X ^ 9 + (2) * X ^ 11 + (3) * X ^ 12 + (2) * X ^ 13 + (-2) * X ^ 14 + (-3) * X ^ 15 + (-2) * X ^ 16 + (1) * X ^ 18 + (-1) * X ^ 19 + (-2) * X ^ 20 + (-1) * X ^ 21 + (1) * X ^ 22 + (3) * X ^ 23 + (2) * X ^ 24 + (-1) * X ^ 26 + (-1) * X ^ 27) := by
  ring

theorem hQ_2_1_2 : ((1 - X) ^ 9 * (1 + X) ^ 2 * (1 + X ^ 2) * (1 + X + X ^ 2) ^ 3 * (1 + X ^ 3 + X ^ 6) * (1 + X + X ^ 2 + X ^ 3 + X ^ 4 + X ^ 5 + X ^ 6) : ℚ⟦X⟧) = ((1 : ℚ⟦X⟧) - X ^ 2) ^ 2 * ((1) * X ^ 0 + (-3) * X ^ 1 + (4) * X ^ 2 + (-6) * X ^ 3 + (9) * X ^ 4 + (-9) * X ^ 5 + (9) * X ^ 6 + (-10) * X ^ 7 + (9) * X ^ 8 + (-9) * X ^ 9 + (12) * X ^ 10 + (-14) * X ^ 11 + (15) * X ^ 12 + (-18) * X ^ 13 + (18) * X ^ 14 + (-15) * X ^ 15 + (14) * X ^ 16 + (-12) * X ^ 17 + (9) * X ^ 18 + (-9) * X ^ 19 + (10) * X ^ 20 + (-9) * X ^ 21 + (9) * X ^ 22 + (-9) * X ^ 23 + (6) * X ^ 24 + (-4) * X ^ 25 + (3) * X ^ 26 + (-1) * X ^ 27) := by
  ring

theorem hQ_4_1_1 : ((1 - X) ^ 9 * (1 + X) ^ 2 * (1 + X ^ 2) * (1 + X + X ^ 2) ^ 3 * (1 + X ^ 3 + X ^ 6) * (1 + X + X ^ 2 + X ^ 3 + X ^ 4 + X ^ 5 + X ^ 6) : ℚ⟦X⟧) = ((1 : ℚ⟦X⟧) - X ^ 4) ^ 1 * ((1) * X ^ 0 + (-3) * X ^ 1 + (2) * X ^ 2 + (3) * X ^ 4 + (-3) * X ^ 5 + (-3) * X ^ 6 + (2) * X ^ 7 + (3) * X ^ 8 + (-1) * X ^ 9 + (-4) * X ^ 11 + (3) * X ^ 12 + (3) * X ^ 15 + (-4) * X ^ 16 + (-1) * X ^ 18 + (3) * X ^ 19 + (2) * X ^ 20 + (-3) * X ^ 21 + (-3) * X ^ 22 + (3) * X ^ 23 + (2) * X ^ 25 + (-3) * X ^ 26 + (1) * X ^ 27) := by
  ring

theorem hQ_1_1_9 : ((1 - X) ^ 9 * (1 + X) ^ 2 * (1 + X ^ 2) * (1 + X + X ^ 2) ^ 3 * (1 + X ^ 3 + X ^ 6) * (1 + X + X ^ 2 + X ^ 3 + X ^ 4 + X ^ 5 + X ^ 6) : ℚ⟦X⟧) = ((1 : ℚ⟦X⟧) - X ^ 1) ^ 9 * ((1) * X ^ 0 + (6) * X ^ 1 + (20) * X ^ 2 + (48) * X ^ 3 + (92) * X ^ 4 + (150) * X ^ 5 + (217) * X ^ 6 + (287) * X ^ 7 + (354) * X ^ 8 + (411) * X ^ 9 + (450) * X ^ 10 + (464) * X ^ 11 + (450) * X ^ 12 + (411) * X ^ 13 + (354) * X ^ 14 + (287) * X ^ 15 + (217) * X ^ 16 + (150) * X ^ 17 + (92) * X ^ 18 + (48) * X ^ 19 + (20) * X ^ 20 + (6) * X ^ 21 + (1) * X ^ 22) := by
  ring

theorem hQ_3_1_3 : ((1 - X) ^ 9 * (1 + X) ^ 2 * (1 + X ^ 2) * (1 + X + X ^ 2) ^ 3 * (1 + X ^ 3 + X ^ 6) * (1 + X + X ^ 2 + X ^ 3 + X ^ 4 + X ^ 5 + X ^ 6) : ℚ⟦X⟧) = ((1 : ℚ⟦X⟧) - X ^ 3) ^ 3 * ((1) * X ^ 0 + (-3) * X ^ 1 + (2) * X ^ 2 + (3) * X ^ 3 + (-7) * X ^ 4 + (6) * X ^ 5 + (1) * X ^ 6 + (-10) * X ^ 7 + (12) * X ^ 8 + (-3) * X ^ 9 + (-9) * X ^ 10 + (14) * X ^ 11 + (-9) * X ^ 12 + (-3) * X ^ 13 + (12) * X ^ 14 + (-10) * X ^ 15 + (1) * X ^ 16 + (6) * X ^ 17 + (-7) * X ^ 18 + (3) * X ^ 19 + (2) * X ^ 20 + (-3) * X ^ 21 + (1) * X ^ 22) := by
  ring

theorem hQ_9_1_1 : ((1 - X) ^ 9 * (1 + X) ^ 2 * (1 + X ^ 2) * (1 + X + X ^ 2) ^ 3 * (1 + X ^ 3 + X ^ 6) * (1 + X + X ^ 2 + X ^ 3 + X ^ 4 + X ^ 5 + X ^ 6) : ℚ⟦X⟧) = ((1 : ℚ⟦X⟧) - X ^ 9) ^ 1 * ((1) * X ^ 0 + (-3) * X ^ 1 + (2) * X ^ 2 + (2) * X ^ 4 + (-5) * X ^ 6 + (2) * X ^ 7 + (3) * X ^ 9 + (-4) * X ^ 11 + (3) * X ^ 13 + (2) * X ^ 15 + (-5) * X ^ 16 + (2) * X ^ 18 + (2) * X ^ 20 + (-3) * X ^ 21 + (1) * X ^ 22) := by
  ring

theorem hQ_1_0_1 : ((1 - X) ^ 9 * (1 + X) ^ 2 * (1 + X ^ 2) * (1 + X + X ^ 2) ^ 3 * (1 + X ^ 3 + X ^ 6) * (1 + X + X ^ 2 + X ^ 3 + X ^ 4 + X ^ 5 + X ^ 6) : ℚ⟦X⟧) = ((1 : ℚ⟦X⟧) - X ^ 1) ^ 1 * ((1) * X ^ 0 + (-2) * X ^ 1 + (2) * X ^ 4 + (2) * X ^ 5 + (-3) * X ^ 6 + (-1) * X ^ 7 + (-1) * X ^ 8 + (1) * X ^ 9 + (4) * X ^ 10 + (-2) * X ^ 11 + (-2) * X ^ 12 + (-1) * X ^ 13 + (-1) * X ^ 14 + (6) * X ^ 15 + (-1) * X ^ 16 + (-1) * X ^ 17 + (-2) * X ^ 18 + (-2) * X ^ 19 + (4) * X ^ 20 + (1) * X ^ 21 + (-1) * X ^ 22 + (-1) * X ^ 23 + (-3) * X ^ 24 + (2) * X ^ 25 + (2) * X ^ 26 + (-2) * X ^ 29 + (1) * X ^ 30) := by
  ring

theorem hD : C (2520 : ℚ) * (X * PowerSeries.mk (fun n => a (n + 1))) =
    C (5040 : ℚ) * PowerSeries.mk (T 1 9 1) + C (2520 : ℚ) * PowerSeries.mk (T 1 8 2) + C (2520 : ℚ) * PowerSeries.mk (T 1 4 1) + C (1680 : ℚ) * PowerSeries.mk (T 1 7 3) + C (3360 : ℚ) * PowerSeries.mk (T 3 7 1) + C (1260 : ℚ) * PowerSeries.mk (T 1 6 4) + C (1260 : ℚ) * PowerSeries.mk (T 1 3 2) + C (2520 : ℚ) * PowerSeries.mk (T 2 3 1) + C (1008 : ℚ) * PowerSeries.mk (T 1 5 5) + C (4032 : ℚ) * PowerSeries.mk (T 1 1 1) + C (840 : ℚ) * PowerSeries.mk (T 1 4 6) + C (840 : ℚ) * PowerSeries.mk (T 1 2 3) + C (1680 : ℚ) * PowerSeries.mk (T 3 4 2) + C (1680 : ℚ) * PowerSeries.mk (T 3 2 1) + C (720 : ℚ) * PowerSeries.mk (T 1 3 7) + C (4320 : ℚ) * PowerSeries.mk (T 7 3 1) + C (630 : ℚ) * PowerSeries.mk (T 1 2 8) + C (630 : ℚ) * PowerSeries.mk (T 1 1 4) + C (1260 : ℚ) * PowerSeries.mk (T 2 1 2) + C (2520 : ℚ) * PowerSeries.mk (T 4 1 1) + C (560 : ℚ) * PowerSeries.mk (T 1 1 9) + C (1120 : ℚ) * PowerSeries.mk (T 3 1 3) + C (3360 : ℚ) * PowerSeries.mk (T 9 1 1) + C (10080 : ℚ) * PowerSeries.mk (T 1 0 1) + (C (-55440 : ℚ) + C (-539280 : ℚ) * X) := by
  ext n
  rcases n with _ | _ | n
  · simp [coeff_C_mul, coeff_C, coeff_X, T]
    norm_num
  · simp [coeff_C_mul, coeff_C, coeff_X, T, a]
    norm_num [Nat.choose_eq_descFactorial_div_factorial, Nat.descFactorial_succ, Nat.factorial]
  · have h := E_eq (n + 1 + 1) (by omega)
    rw [coeff_C_mul, coeff_succ_X_mul, coeff_mk]
    simp only [a, if_neg (show n + 1 + 1 ≠ 1 by omega)]
    simp only [map_add, coeff_C_mul, coeff_mk, coeff_C, coeff_X, if_neg (show n + 1 + 1 ≠ 0 by omega),
      if_neg (show n + 1 + 1 ≠ 1 by omega), mul_zero, add_zero]
    linarith [h]

set_option maxHeartbeats 20000000 in
theorem main' : X * PowerSeries.mk (fun n => a (n + 1)) * ((1 - X) ^ 9 * (1 + X) ^ 2 * (1 + X ^ 2) * (1 + X + X ^ 2) ^ 3 * (1 + X ^ 3 + X ^ 6) *
        (1 + X + X ^ 2 + X ^ 3 + X ^ 4 + X ^ 5 + X ^ 6)) = 2 * X * (1 + 763 * X + 905 * X ^ 2 + 1871 * X ^ 3 + 2142 * X ^ 4 + 2318 * X ^ 5
        + 2333 * X ^ 6 + 1022 * X ^ 7 + 602 * X ^ 8 - 348 * X ^ 9 - 1422 * X ^ 10
        - 1599 * X ^ 11 - 2949 * X ^ 12 - 3041 * X ^ 13 - 2413 * X ^ 14 - 2329 * X ^ 15
        - 316 * X ^ 16 - 538 * X ^ 17 + 175 * X ^ 18 + 703 * X ^ 19 + 562 * X ^ 20
        + 1446 * X ^ 21 + 852 * X ^ 22 + 147 * X ^ 23 + 48 * X ^ 24 - 646 * X ^ 25
        - 6 * X ^ 26 + 224 * X ^ 27 + 16 * X ^ 28 + 184 * X ^ 29 - 310 * X ^ 30
        + 107 * X ^ 31) := by
  have h1 := hD
  simp only [map_ofNat, map_neg, map_one, map_zero, one_mul] at h1
  obtain ⟨Q, hQ⟩ : ∃ Q : ℚ⟦X⟧, Q = ((1 - X) ^ 9 * (1 + X) ^ 2 * (1 + X ^ 2) * (1 + X + X ^ 2) ^ 3 * (1 + X ^ 3 + X ^ 6) *
        (1 + X + X ^ 2 + X ^ 3 + X ^ 4 + X ^ 5 + X ^ 6)) := ⟨_, rfl⟩
  have t_1_9_1 : PowerSeries.mk (T 1 9 1) * Q = (C (1 : ℚ) * X ^ 0) * ((1) * X ^ 0 + (-2) * X ^ 1 + (2) * X ^ 4 + (2) * X ^ 5 + (-3) * X ^ 6 + (-1) * X ^ 7 + (-1) * X ^ 8 + (1) * X ^ 9 + (4) * X ^ 10 + (-2) * X ^ 11 + (-2) * X ^ 12 + (-1) * X ^ 13 + (-1) * X ^ 14 + (6) * X ^ 15 + (-1) * X ^ 16 + (-1) * X ^ 17 + (-2) * X ^ 18 + (-2) * X ^ 19 + (4) * X ^ 20 + (1) * X ^ 21 + (-1) * X ^ 22 + (-1) * X ^ 23 + (-3) * X ^ 24 + (2) * X ^ 25 + (2) * X ^ 26 + (-2) * X ^ 29 + (1) * X ^ 30) := by
    rw [hQ, hQ_1_9_1, ← mul_assoc, mul_comm (PowerSeries.mk (T 1 9 1)), hN_1_9_1]
  have t_1_8_2 : PowerSeries.mk (T 1 8 2) * Q = (C (1 : ℚ) * X ^ 0 + C (7 : ℚ) * X ^ 1) * ((1) * X ^ 0 + (-1) * X ^ 1 + (-1) * X ^ 2 + (-1) * X ^ 3 + (1) * X ^ 4 + (3) * X ^ 5 + (-1) * X ^ 7 + (-2) * X ^ 8 + (-1) * X ^ 9 + (3) * X ^ 10 + (1) * X ^ 11 + (-1) * X ^ 12 + (-2) * X ^ 13 + (-3) * X ^ 14 + (3) * X ^ 15 + (2) * X ^ 16 + (1) * X ^ 17 + (-1) * X ^ 18 + (-3) * X ^ 19 + (1) * X ^ 20 + (2) * X ^ 21 + (1) * X ^ 22 + (-3) * X ^ 24 + (-1) * X ^ 25 + (1) * X ^ 26 + (1) * X ^ 27 + (1) * X ^ 28 + (-1) * X ^ 29) := by
    rw [hQ, hQ_1_8_2, ← mul_assoc, mul_comm (PowerSeries.mk (T 1 8 2)), hN_1_8_2]
  have t_1_4_1 : PowerSeries.mk (T 1 4 1) * Q = (C (1 : ℚ) * X ^ 0) * ((1) * X ^ 0 + (-2) * X ^ 1 + (2) * X ^ 4 + (2) * X ^ 5 + (-3) * X ^ 6 + (-1) * X ^ 7 + (-1) * X ^ 8 + (1) * X ^ 9 + (4) * X ^ 10 + (-2) * X ^ 11 + (-2) * X ^ 12 + (-1) * X ^ 13 + (-1) * X ^ 14 + (6) * X ^ 15 + (-1) * X ^ 16 + (-1) * X ^ 17 + (-2) * X ^ 18 + (-2) * X ^ 19 + (4) * X ^ 20 + (1) * X ^ 21 + (-1) * X ^ 22 + (-1) * X ^ 23 + (-3) * X ^ 24 + (2) * X ^ 25 + (2) * X ^ 26 + (-2) * X ^ 29 + (1) * X ^ 30) := by
    rw [hQ, hQ_1_4_1, ← mul_assoc, mul_comm (PowerSeries.mk (T 1 4 1)), hN_1_4_1]
  have t_1_7_3 : PowerSeries.mk (T 1 7 3) * Q = (C (1 : ℚ) * X ^ 0 + C (33 : ℚ) * X ^ 1 + C (15 : ℚ) * X ^ 2) * ((1) * X ^ 0 + (-1) * X ^ 2 + (-2) * X ^ 3 + (-1) * X ^ 4 + (2) * X ^ 5 + (2) * X ^ 6 + (1) * X ^ 7 + (-1) * X ^ 8 + (-2) * X ^ 9 + (1) * X ^ 10 + (2) * X ^ 11 + (1) * X ^ 12 + (-1) * X ^ 13 + (-4) * X ^ 14 + (-1) * X ^ 15 + (1) * X ^ 16 + (2) * X ^ 17 + (1) * X ^ 18 + (-2) * X ^ 19 + (-1) * X ^ 20 + (1) * X ^ 21 + (2) * X ^ 22 + (2) * X ^ 23 + (-1) * X ^ 24 + (-2) * X ^ 25 + (-1) * X ^ 26 + (1) * X ^ 28) := by
    rw [hQ, hQ_1_7_3, ← mul_assoc, mul_comm (PowerSeries.mk (T 1 7 3)), hN_1_7_3]
  have t_3_7_1 : PowerSeries.mk (T 3 7 1) * Q = (C (1 : ℚ) * X ^ 0) * ((1) * X ^ 0 + (-3) * X ^ 1 + (2) * X ^ 2 + (1) * X ^ 3 + (-1) * X ^ 4 + (2) * X ^ 5 + (-4) * X ^ 6 + (1) * X ^ 7 + (2) * X ^ 8 + (-2) * X ^ 9 + (4) * X ^ 10 + (-4) * X ^ 11 + (-2) * X ^ 12 + (5) * X ^ 13 + (-4) * X ^ 14 + (5) * X ^ 15 + (-2) * X ^ 16 + (-4) * X ^ 17 + (4) * X ^ 18 + (-2) * X ^ 19 + (2) * X ^ 20 + (1) * X ^ 21 + (-4) * X ^ 22 + (2) * X ^ 23 + (-1) * X ^ 24 + (1) * X ^ 25 + (2) * X ^ 26 + (-3) * X ^ 27 + (1) * X ^ 28) := by
    rw [hQ, hQ_3_7_1, ← mul_assoc, mul_comm (PowerSeries.mk (T 3 7 1)), hN_3_7_1]
  have t_1_6_4 : PowerSeries.mk (T 1 6 4) * Q = (C (1 : ℚ) * X ^ 0 + C (80 : ℚ) * X ^ 1 + C (125 : ℚ) * X ^ 2 + C (10 : ℚ) * X ^ 3) * ((1) * X ^ 0 + (1) * X ^ 1 + (-2) * X ^ 3 + (-3) * X ^ 4 + (-1) * X ^ 5 + (1) * X ^ 6 + (2) * X ^ 7 + (1) * X ^ 8 + (-1) * X ^ 9 + (2) * X ^ 11 + (3) * X ^ 12 + (2) * X ^ 13 + (-2) * X ^ 14 + (-3) * X ^ 15 + (-2) * X ^ 16 + (1) * X ^ 18 + (-1) * X ^ 19 + (-2) * X ^ 20 + (-1) * X ^ 21 + (1) * X ^ 22 + (3) * X ^ 23 + (2) * X ^ 24 + (-1) * X ^ 26 + (-1) * X ^ 27) := by
    rw [hQ, hQ_1_6_4, ← mul_assoc, mul_comm (PowerSeries.mk (T 1 6 4)), hN_1_6_4]
  have t_1_3_2 : PowerSeries.mk (T 1 3 2) * Q = (C (1 : ℚ) * X ^ 0 + C (2 : ℚ) * X ^ 1) * ((1) * X ^ 0 + (-1) * X ^ 1 + (-1) * X ^ 2 + (-1) * X ^ 3 + (1) * X ^ 4 + (3) * X ^ 5 + (-1) * X ^ 7 + (-2) * X ^ 8 + (-1) * X ^ 9 + (3) * X ^ 10 + (1) * X ^ 11 + (-1) * X ^ 12 + (-2) * X ^ 13 + (-3) * X ^ 14 + (3) * X ^ 15 + (2) * X ^ 16 + (1) * X ^ 17 + (-1) * X ^ 18 + (-3) * X ^ 19 + (1) * X ^ 20 + (2) * X ^ 21 + (1) * X ^ 22 + (-3) * X ^ 24 + (-1) * X ^ 25 + (1) * X ^ 26 + (1) * X ^ 27 + (1) * X ^ 28 + (-1) * X ^ 29) := by
    rw [hQ, hQ_1_3_2, ← mul_assoc, mul_comm (PowerSeries.mk (T 1 3 2)), hN_1_3_2]
  have t_2_3_1 : PowerSeries.mk (T 2 3 1) * Q = (C (1 : ℚ) * X ^ 0) * ((1) * X ^ 0 + (-3) * X ^ 1 + (3) * X ^ 2 + (-3) * X ^ 3 + (5) * X ^ 4 + (-3) * X ^ 5 + (-1) * X ^ 7 + (1) * X ^ 9 + (3) * X ^ 10 + (-5) * X ^ 11 + (3) * X ^ 12 + (-4) * X ^ 13 + (3) * X ^ 14 + (3) * X ^ 15 + (-4) * X ^ 16 + (3) * X ^ 17 + (-5) * X ^ 18 + (3) * X ^ 19 + (1) * X ^ 20 + (-1) * X ^ 22 + (-3) * X ^ 24 + (5) * X ^ 25 + (-3) * X ^ 26 + (3) * X ^ 27 + (-3) * X ^ 28 + (1) * X ^ 29) := by
    rw [hQ, hQ_2_3_1, ← mul_assoc, mul_comm (PowerSeries.mk (T 2 3 1)), hN_2_3_1]
  have t_1_5_5 : PowerSeries.mk (T 1 5 5) * Q = (C (1 : ℚ) * X ^ 0 + C (121 : ℚ) * X ^ 1 + C (381 : ℚ) * X ^ 2 + C (121 : ℚ) * X ^ 3 + C (1 : ℚ) * X ^ 4) * ((1) * X ^ 0 + (2) * X ^ 1 + (2) * X ^ 2 + (-3) * X ^ 4 + (-4) * X ^ 5 + (-3) * X ^ 6 + (-1) * X ^ 7 + (-1) * X ^ 9 + (-1) * X ^ 10 + (1) * X ^ 11 + (4) * X ^ 12 + (6) * X ^ 13 + (4) * X ^ 14 + (1) * X ^ 15 + (-1) * X ^ 16 + (-1) * X ^ 17 + (-1) * X ^ 19 + (-3) * X ^ 20 + (-4) * X ^ 21 + (-3) * X ^ 22 + (2) * X ^ 24 + (2) * X ^ 25 + (1) * X ^ 26) := by
    rw [hQ, hQ_1_5_5, ← mul_assoc, mul_comm (PowerSeries.mk (T 1 5 5)), hN_1_5_5]
  have t_1_1_1 : PowerSeries.mk (T 1 1 1) * Q = (C (1 : ℚ) * X ^ 0) * ((1) * X ^ 0 + (-2) * X ^ 1 + (2) * X ^ 4 + (2) * X ^ 5 + (-3) * X ^ 6 + (-1) * X ^ 7 + (-1) * X ^ 8 + (1) * X ^ 9 + (4) * X ^ 10 + (-2) * X ^ 11 + (-2) * X ^ 12 + (-1) * X ^ 13 + (-1) * X ^ 14 + (6) * X ^ 15 + (-1) * X ^ 16 + (-1) * X ^ 17 + (-2) * X ^ 18 + (-2) * X ^ 19 + (4) * X ^ 20 + (1) * X ^ 21 + (-1) * X ^ 22 + (-1) * X ^ 23 + (-3) * X ^ 24 + (2) * X ^ 25 + (2) * X ^ 26 + (-2) * X ^ 29 + (1) * X ^ 30) := by
    rw [hQ, hQ_1_1_1, ← mul_assoc, mul_comm (PowerSeries.mk (T 1 1 1)), hN_1_1_1]
  have t_1_4_6 : PowerSeries.mk (T 1 4 6) * Q = (C (1 : ℚ) * X ^ 0 + C (120 : ℚ) * X ^ 1 + C (546 : ℚ) * X ^ 2 + C (336 : ℚ) * X ^ 3 + C (21 : ℚ) * X ^ 4) * ((1) * X ^ 0 + (3) * X ^ 1 + (5) * X ^ 2 + (5) * X ^ 3 + (2) * X ^ 4 + (-2) * X ^ 5 + (-5) * X ^ 6 + (-6) * X ^ 7 + (-6) * X ^ 8 + (-7) * X ^ 9 + (-8) * X ^ 10 + (-7) * X ^ 11 + (-3) * X ^ 12 + (3) * X ^ 13 + (7) * X ^ 14 + (8) * X ^ 15 + (7) * X ^ 16 + (6) * X ^ 17 + (6) * X ^ 18 + (5) * X ^ 19 + (2) * X ^ 20 + (-2) * X ^ 21 + (-5) * X ^ 22 + (-5) * X ^ 23 + (-3) * X ^ 24 + (-1) * X ^ 25) := by
    rw [hQ, hQ_1_4_6, ← mul_assoc, mul_comm (PowerSeries.mk (T 1 4 6)), hN_1_4_6]
  have t_1_2_3 : PowerSeries.mk (T 1 2 3) * Q = (C (1 : ℚ) * X ^ 0 + C (3 : ℚ) * X ^ 1) * ((1) * X ^ 0 + (-1) * X ^ 2 + (-2) * X ^ 3 + (-1) * X ^ 4 + (2) * X ^ 5 + (2) * X ^ 6 + (1) * X ^ 7 + (-1) * X ^ 8 + (-2) * X ^ 9 + (1) * X ^ 10 + (2) * X ^ 11 + (1) * X ^ 12 + (-1) * X ^ 13 + (-4) * X ^ 14 + (-1) * X ^ 15 + (1) * X ^ 16 + (2) * X ^ 17 + (1) * X ^ 18 + (-2) * X ^ 19 + (-1) * X ^ 20 + (1) * X ^ 21 + (2) * X ^ 22 + (2) * X ^ 23 + (-1) * X ^ 24 + (-2) * X ^ 25 + (-1) * X ^ 26 + (1) * X ^ 28) := by
    rw [hQ, hQ_1_2_3, ← mul_assoc, mul_comm (PowerSeries.mk (T 1 2 3)), hN_1_2_3]
  have t_3_4_2 : PowerSeries.mk (T 3 4 2) * Q = (C (1 : ℚ) * X ^ 0 + C (3 : ℚ) * X ^ 3) * ((1) * X ^ 0 + (-3) * X ^ 1 + (2) * X ^ 2 + (2) * X ^ 3 + (-4) * X ^ 4 + (4) * X ^ 5 + (-2) * X ^ 6 + (-3) * X ^ 7 + (6) * X ^ 8 + (-4) * X ^ 9 + (1) * X ^ 10 + (2) * X ^ 11 + (-6) * X ^ 12 + (6) * X ^ 13 + (-2) * X ^ 14 + (-1) * X ^ 15 + (4) * X ^ 16 + (-6) * X ^ 17 + (3) * X ^ 18 + (2) * X ^ 19 + (-4) * X ^ 20 + (4) * X ^ 21 + (-2) * X ^ 22 + (-2) * X ^ 23 + (3) * X ^ 24 + (-1) * X ^ 25) := by
    rw [hQ, hQ_3_4_2, ← mul_assoc, mul_comm (PowerSeries.mk (T 3 4 2)), hN_3_4_2]
  have t_3_2_1 : PowerSeries.mk (T 3 2 1) * Q = (C (1 : ℚ) * X ^ 0) * ((1) * X ^ 0 + (-3) * X ^ 1 + (2) * X ^ 2 + (1) * X ^ 3 + (-1) * X ^ 4 + (2) * X ^ 5 + (-4) * X ^ 6 + (1) * X ^ 7 + (2) * X ^ 8 + (-2) * X ^ 9 + (4) * X ^ 10 + (-4) * X ^ 11 + (-2) * X ^ 12 + (5) * X ^ 13 + (-4) * X ^ 14 + (5) * X ^ 15 + (-2) * X ^ 16 + (-4) * X ^ 17 + (4) * X ^ 18 + (-2) * X ^ 19 + (2) * X ^ 20 + (1) * X ^ 21 + (-4) * X ^ 22 + (2) * X ^ 23 + (-1) * X ^ 24 + (1) * X ^ 25 + (2) * X ^ 26 + (-3) * X ^ 27 + (1) * X ^ 28) := by
    rw [hQ, hQ_3_2_1, ← mul_assoc, mul_comm (PowerSeries.mk (T 3 2 1)), hN_3_2_1]
  have t_1_3_7 : PowerSeries.mk (T 1 3 7) * Q = (C (1 : ℚ) * X ^ 0 + C (77 : ℚ) * X ^ 1 + C (357 : ℚ) * X ^ 2 + C (266 : ℚ) * X ^ 3 + C (28 : ℚ) * X ^ 4) * ((1) * X ^ 0 + (4) * X ^ 1 + (9) * X ^ 2 + (14) * X ^ 3 + (16) * X ^ 4 + (14) * X ^ 5 + (9) * X ^ 6 + (3) * X ^ 7 + (-3) * X ^ 8 + (-10) * X ^ 9 + (-18) * X ^ 10 + (-25) * X ^ 11 + (-28) * X ^ 12 + (-25) * X ^ 13 + (-18) * X ^ 14 + (-10) * X ^ 15 + (-3) * X ^ 16 + (3) * X ^ 17 + (9) * X ^ 18 + (14) * X ^ 19 + (16) * X ^ 20 + (14) * X ^ 21 + (9) * X ^ 22 + (4) * X ^ 23 + (1) * X ^ 24) := by
    rw [hQ, hQ_1_3_7, ← mul_assoc, mul_comm (PowerSeries.mk (T 1 3 7)), hN_1_3_7]
  have t_7_3_1 : PowerSeries.mk (T 7 3 1) * Q = (C (1 : ℚ) * X ^ 0) * ((1) * X ^ 0 + (-3) * X ^ 1 + (2) * X ^ 2 + (2) * X ^ 4 + (-5) * X ^ 6 + (3) * X ^ 7 + (-3) * X ^ 8 + (4) * X ^ 9 + (3) * X ^ 10 + (-4) * X ^ 11 + (-4) * X ^ 13 + (3) * X ^ 14 + (4) * X ^ 15 + (-3) * X ^ 16 + (3) * X ^ 17 + (-5) * X ^ 18 + (2) * X ^ 20 + (2) * X ^ 22 + (-3) * X ^ 23 + (1) * X ^ 24) := by
    rw [hQ, hQ_7_3_1, ← mul_assoc, mul_comm (PowerSeries.mk (T 7 3 1)), hN_7_3_1]
  have t_1_2_8 : PowerSeries.mk (T 1 2 8) * Q = (C (1 : ℚ) * X ^ 0 + C (28 : ℚ) * X ^ 1 + C (70 : ℚ) * X ^ 2 + C (28 : ℚ) * X ^ 3 + C (1 : ℚ) * X ^ 4) * ((1) * X ^ 0 + (5) * X ^ 1 + (14) * X ^ 2 + (28) * X ^ 3 + (44) * X ^ 4 + (58) * X ^ 5 + (67) * X ^ 6 + (70) * X ^ 7 + (67) * X ^ 8 + (57) * X ^ 9 + (39) * X ^ 10 + (14) * X ^ 11 + (-14) * X ^ 12 + (-39) * X ^ 13 + (-57) * X ^ 14 + (-67) * X ^ 15 + (-70) * X ^ 16 + (-67) * X ^ 17 + (-58) * X ^ 18 + (-44) * X ^ 19 + (-28) * X ^ 20 + (-14) * X ^ 21 + (-5) * X ^ 22 + (-1) * X ^ 23) := by
    rw [hQ, hQ_1_2_8, ← mul_assoc, mul_comm (PowerSeries.mk (T 1 2 8)), hN_1_2_8]
  have t_1_1_4 : PowerSeries.mk (T 1 1 4) * Q = (C (1 : ℚ) * X ^ 0) * ((1) * X ^ 0 + (1) * X ^ 1 + (-2) * X ^ 3 + (-3) * X ^ 4 + (-1) * X ^ 5 + (1) * X ^ 6 + (2) * X ^ 7 + (1) * X ^ 8 + (-1) * X ^ 9 + (2) * X ^ 11 + (3) * X ^ 12 + (2) * X ^ 13 + (-2) * X ^ 14 + (-3) * X ^ 15 + (-2) * X ^ 16 + (1) * X ^ 18 + (-1) * X ^ 19 + (-2) * X ^ 20 + (-1) * X ^ 21 + (1) * X ^ 22 + (3) * X ^ 23 + (2) * X ^ 24 + (-1) * X ^ 26 + (-1) * X ^ 27) := by
    rw [hQ, hQ_1_1_4, ← mul_assoc, mul_comm (PowerSeries.mk (T 1 1 4)), hN_1_1_4]
  have t_2_1_2 : PowerSeries.mk (T 2 1 2) * Q = (C (1 : ℚ) * X ^ 0) * ((1) * X ^ 0 + (-3) * X ^ 1 + (4) * X ^ 2 + (-6) * X ^ 3 + (9) * X ^ 4 + (-9) * X ^ 5 + (9) * X ^ 6 + (-10) * X ^ 7 + (9) * X ^ 8 + (-9) * X ^ 9 + (12) * X ^ 10 + (-14) * X ^ 11 + (15) * X ^ 12 + (-18) * X ^ 13 + (18) * X ^ 14 + (-15) * X ^ 15 + (14) * X ^ 16 + (-12) * X ^ 17 + (9) * X ^ 18 + (-9) * X ^ 19 + (10) * X ^ 20 + (-9) * X ^ 21 + (9) * X ^ 22 + (-9) * X ^ 23 + (6) * X ^ 24 + (-4) * X ^ 25 + (3) * X ^ 26 + (-1) * X ^ 27) := by
    rw [hQ, hQ_2_1_2, ← mul_assoc, mul_comm (PowerSeries.mk (T 2 1 2)), hN_2_1_2]
  have t_4_1_1 : PowerSeries.mk (T 4 1 1) * Q = (C (1 : ℚ) * X ^ 0) * ((1) * X ^ 0 + (-3) * X ^ 1 + (2) * X ^ 2 + (3) * X ^ 4 + (-3) * X ^ 5 + (-3) * X ^ 6 + (2) * X ^ 7 + (3) * X ^ 8 + (-1) * X ^ 9 + (-4) * X ^ 11 + (3) * X ^ 12 + (3) * X ^ 15 + (-4) * X ^ 16 + (-1) * X ^ 18 + (3) * X ^ 19 + (2) * X ^ 20 + (-3) * X ^ 21 + (-3) * X ^ 22 + (3) * X ^ 23 + (2) * X ^ 25 + (-3) * X ^ 26 + (1) * X ^ 27) := by
    rw [hQ, hQ_4_1_1, ← mul_assoc, mul_comm (PowerSeries.mk (T 4 1 1)), hN_4_1_1]
  have t_1_1_9 : PowerSeries.mk (T 1 1 9) * Q = (C (1 : ℚ) * X ^ 0) * ((1) * X ^ 0 + (6) * X ^ 1 + (20) * X ^ 2 + (48) * X ^ 3 + (92) * X ^ 4 + (150) * X ^ 5 + (217) * X ^ 6 + (287) * X ^ 7 + (354) * X ^ 8 + (411) * X ^ 9 + (450) * X ^ 10 + (464) * X ^ 11 + (450) * X ^ 12 + (411) * X ^ 13 + (354) * X ^ 14 + (287) * X ^ 15 + (217) * X ^ 16 + (150) * X ^ 17 + (92) * X ^ 18 + (48) * X ^ 19 + (20) * X ^ 20 + (6) * X ^ 21 + (1) * X ^ 22) := by
    rw [hQ, hQ_1_1_9, ← mul_assoc, mul_comm (PowerSeries.mk (T 1 1 9)), hN_1_1_9]
  have t_3_1_3 : PowerSeries.mk (T 3 1 3) * Q = (C (1 : ℚ) * X ^ 0) * ((1) * X ^ 0 + (-3) * X ^ 1 + (2) * X ^ 2 + (3) * X ^ 3 + (-7) * X ^ 4 + (6) * X ^ 5 + (1) * X ^ 6 + (-10) * X ^ 7 + (12) * X ^ 8 + (-3) * X ^ 9 + (-9) * X ^ 10 + (14) * X ^ 11 + (-9) * X ^ 12 + (-3) * X ^ 13 + (12) * X ^ 14 + (-10) * X ^ 15 + (1) * X ^ 16 + (6) * X ^ 17 + (-7) * X ^ 18 + (3) * X ^ 19 + (2) * X ^ 20 + (-3) * X ^ 21 + (1) * X ^ 22) := by
    rw [hQ, hQ_3_1_3, ← mul_assoc, mul_comm (PowerSeries.mk (T 3 1 3)), hN_3_1_3]
  have t_9_1_1 : PowerSeries.mk (T 9 1 1) * Q = (C (1 : ℚ) * X ^ 0) * ((1) * X ^ 0 + (-3) * X ^ 1 + (2) * X ^ 2 + (2) * X ^ 4 + (-5) * X ^ 6 + (2) * X ^ 7 + (3) * X ^ 9 + (-4) * X ^ 11 + (3) * X ^ 13 + (2) * X ^ 15 + (-5) * X ^ 16 + (2) * X ^ 18 + (2) * X ^ 20 + (-3) * X ^ 21 + (1) * X ^ 22) := by
    rw [hQ, hQ_9_1_1, ← mul_assoc, mul_comm (PowerSeries.mk (T 9 1 1)), hN_9_1_1]
  have t_1_0_1 : PowerSeries.mk (T 1 0 1) * Q = (C (1 : ℚ) * X ^ 0) * ((1) * X ^ 0 + (-2) * X ^ 1 + (2) * X ^ 4 + (2) * X ^ 5 + (-3) * X ^ 6 + (-1) * X ^ 7 + (-1) * X ^ 8 + (1) * X ^ 9 + (4) * X ^ 10 + (-2) * X ^ 11 + (-2) * X ^ 12 + (-1) * X ^ 13 + (-1) * X ^ 14 + (6) * X ^ 15 + (-1) * X ^ 16 + (-1) * X ^ 17 + (-2) * X ^ 18 + (-2) * X ^ 19 + (4) * X ^ 20 + (1) * X ^ 21 + (-1) * X ^ 22 + (-1) * X ^ 23 + (-3) * X ^ 24 + (2) * X ^ 25 + (2) * X ^ 26 + (-2) * X ^ 29 + (1) * X ^ 30) := by
    rw [hQ, hQ_1_0_1, ← mul_assoc, mul_comm (PowerSeries.mk (T 1 0 1)), hN_1_0_1]
  have h0 : (2520 : ℚ⟦X⟧) ≠ 0 := by
    rw [show (2520 : ℚ⟦X⟧) = C (2520 : ℚ) from (map_ofNat C 2520).symm]
    exact (map_ne_zero_iff _ (PowerSeries.C_injective)).2 (by norm_num)
  have h2 : (2520 : ℚ⟦X⟧) * (X * PowerSeries.mk (fun n => a (n + 1)) * Q) = 2520 * (2 * X * (1 + 763 * X + 905 * X ^ 2 + 1871 * X ^ 3 + 2142 * X ^ 4 + 2318 * X ^ 5
        + 2333 * X ^ 6 + 1022 * X ^ 7 + 602 * X ^ 8 - 348 * X ^ 9 - 1422 * X ^ 10
        - 1599 * X ^ 11 - 2949 * X ^ 12 - 3041 * X ^ 13 - 2413 * X ^ 14 - 2329 * X ^ 15
        - 316 * X ^ 16 - 538 * X ^ 17 + 175 * X ^ 18 + 703 * X ^ 19 + 562 * X ^ 20
        + 1446 * X ^ 21 + 852 * X ^ 22 + 147 * X ^ 23 + 48 * X ^ 24 - 646 * X ^ 25
        - 6 * X ^ 26 + 224 * X ^ 27 + 16 * X ^ 28 + 184 * X ^ 29 - 310 * X ^ 30
        + 107 * X ^ 31)) := by
    rw [← mul_assoc, h1]
    simp only [add_mul]
    rw [mul_assoc (5040 : ℚ⟦X⟧) (PowerSeries.mk (T 1 9 1)) Q, t_1_9_1, mul_assoc (2520 : ℚ⟦X⟧) (PowerSeries.mk (T 1 8 2)) Q, t_1_8_2, mul_assoc (2520 : ℚ⟦X⟧) (PowerSeries.mk (T 1 4 1)) Q, t_1_4_1, mul_assoc (1680 : ℚ⟦X⟧) (PowerSeries.mk (T 1 7 3)) Q, t_1_7_3, mul_assoc (3360 : ℚ⟦X⟧) (PowerSeries.mk (T 3 7 1)) Q, t_3_7_1, mul_assoc (1260 : ℚ⟦X⟧) (PowerSeries.mk (T 1 6 4)) Q, t_1_6_4, mul_assoc (1260 : ℚ⟦X⟧) (PowerSeries.mk (T 1 3 2)) Q, t_1_3_2, mul_assoc (2520 : ℚ⟦X⟧) (PowerSeries.mk (T 2 3 1)) Q, t_2_3_1, mul_assoc (1008 : ℚ⟦X⟧) (PowerSeries.mk (T 1 5 5)) Q, t_1_5_5, mul_assoc (4032 : ℚ⟦X⟧) (PowerSeries.mk (T 1 1 1)) Q, t_1_1_1, mul_assoc (840 : ℚ⟦X⟧) (PowerSeries.mk (T 1 4 6)) Q, t_1_4_6, mul_assoc (840 : ℚ⟦X⟧) (PowerSeries.mk (T 1 2 3)) Q, t_1_2_3, mul_assoc (1680 : ℚ⟦X⟧) (PowerSeries.mk (T 3 4 2)) Q, t_3_4_2, mul_assoc (1680 : ℚ⟦X⟧) (PowerSeries.mk (T 3 2 1)) Q, t_3_2_1, mul_assoc (720 : ℚ⟦X⟧) (PowerSeries.mk (T 1 3 7)) Q, t_1_3_7, mul_assoc (4320 : ℚ⟦X⟧) (PowerSeries.mk (T 7 3 1)) Q, t_7_3_1, mul_assoc (630 : ℚ⟦X⟧) (PowerSeries.mk (T 1 2 8)) Q, t_1_2_8, mul_assoc (630 : ℚ⟦X⟧) (PowerSeries.mk (T 1 1 4)) Q, t_1_1_4, mul_assoc (1260 : ℚ⟦X⟧) (PowerSeries.mk (T 2 1 2)) Q, t_2_1_2, mul_assoc (2520 : ℚ⟦X⟧) (PowerSeries.mk (T 4 1 1)) Q, t_4_1_1, mul_assoc (560 : ℚ⟦X⟧) (PowerSeries.mk (T 1 1 9)) Q, t_1_1_9, mul_assoc (1120 : ℚ⟦X⟧) (PowerSeries.mk (T 3 1 3)) Q, t_3_1_3, mul_assoc (3360 : ℚ⟦X⟧) (PowerSeries.mk (T 9 1 1)) Q, t_9_1_1, mul_assoc (10080 : ℚ⟦X⟧) (PowerSeries.mk (T 1 0 1)) Q, t_1_0_1]
    rw [hQ]
    simp only [map_ofNat, map_neg, map_one, map_zero]
    ring
  rw [← hQ]
  exact mul_left_cancel₀ h0 h2

end A296362H

open OMA.S_oeis_a296362 in
theorem OMA.solution : type_of% @OMA.S_oeis_a296362.main := by
  rw [PowerSeries.eq_mul_inv_iff_mul_eq (by simp)]
  exact A296362H.main'

-- The statement statements/oeis-a296362.lean is now merged upstream; this proof was re-checked against it (tools/check.sh: accepted).
