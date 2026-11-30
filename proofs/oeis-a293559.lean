import OMAStatements.S_oeis_a293559

open Polynomial

namespace OMA.Aux293559

noncomputable def F (n : ℕ) : ℤ[X] := C (n : ℤ) * X ^ n - C ((n : ℤ) + 1)

theorem key_complex (n : ℕ) (hn : 1 ≤ n) (g : ℂ[X]) (hg0 : g ≠ 0)
    (hg : ∀ α ∈ g.roots, (n : ℂ) * α ^ n = (n : ℂ) + 1) :
    (g.coeff 0) ^ n * (n : ℂ) ^ g.natDegree =
      g.leadingCoeff ^ n * ((-1) ^ n * ((n : ℂ) + 1)) ^ g.natDegree := by
  have hroots : Multiset.card g.roots = g.natDegree :=
    splits_iff_card_roots.mp (IsAlgClosed.splits g)
  have e := C_leadingCoeff_mul_prod_multiset_X_sub_C hroots
  have h0 : g.coeff 0 = g.leadingCoeff * (g.roots.map fun a => -a).prod := by
    conv_lhs => rw [← e]
    rw [coeff_zero_eq_eval_zero, eval_mul, eval_C, eval_multiset_prod, Multiset.map_map]
    congr 2
    apply Multiset.map_congr rfl
    intro a _
    simp
  rw [h0, mul_pow, ← hroots, mul_assoc]
  congr 1
  rw [← Multiset.prod_map_pow, ← Multiset.prod_replicate, ← Multiset.map_const',
    ← Multiset.prod_map_mul, ← Multiset.prod_replicate, ← Multiset.map_const']
  congr 1
  apply Multiset.map_congr rfl
  intro a ha
  rw [← hg a ha, neg_pow a n]
  ring


theorem F_coeff (n k : ℕ) : (F n).coeff k =
    (if k = n then (n : ℤ) else 0) - (if k = 0 then (n : ℤ) + 1 else 0) := by
  unfold F
  rw [coeff_sub, coeff_C_mul, coeff_X_pow, coeff_C]
  by_cases h1 : k = n <;> by_cases h2 : k = 0 <;> simp [h1, h2]

theorem F_natDegree {n : ℕ} (hn : 1 ≤ n) : (F n).natDegree = n := by
  unfold F
  rw [natDegree_sub_C, natDegree_C_mul_X_pow n (n : ℤ) (by exact_mod_cast (by omega : n ≠ 0))]

theorem F_ne_zero {n : ℕ} (hn : 1 ≤ n) : F n ≠ 0 := by
  intro h
  have := F_coeff n n
  rw [h] at this
  simp at this
  split_ifs at this <;> omega

theorem key_int {n : ℕ} (hn : 1 ≤ n) (g h : ℤ[X]) (hgh : F n = g * h) :
    (g.coeff 0) ^ n * (n : ℤ) ^ g.natDegree =
      g.leadingCoeff ^ n * ((-1) ^ n * ((n : ℤ) + 1)) ^ g.natDegree := by
  have hinj : Function.Injective (Int.castRingHom ℂ) := RingHom.injective_int _
  have hF0 := F_ne_zero hn
  have hg0 : g ≠ 0 := by rintro rfl; simp at hgh; exact hF0 hgh
  have hgC0 : g.map (Int.castRingHom ℂ) ≠ 0 := (Polynomial.map_ne_zero_iff hinj).mpr hg0
  have key := key_complex n hn (g.map (Int.castRingHom ℂ)) hgC0 (by
    intro α hα
    have hr : (g.map (Int.castRingHom ℂ)).eval α = 0 := (mem_roots hgC0).mp hα
    have hF : ((F n).map (Int.castRingHom ℂ)).eval α = 0 := by
      rw [hgh, Polynomial.map_mul, eval_mul, hr, zero_mul]
    simp [F] at hF
    linear_combination hF)
  rw [natDegree_map_eq_of_injective hinj, leadingCoeff_map_of_injective hinj, coeff_map] at key
  have : ((g.coeff 0 ^ n * (n : ℤ) ^ g.natDegree : ℤ) : ℂ) =
      ((g.leadingCoeff ^ n * ((-1) ^ n * ((n : ℤ) + 1)) ^ g.natDegree : ℤ) : ℂ) := by
    push_cast
    simpa using key
  exact_mod_cast this


theorem no_consec_pow (e w t : ℕ) (ht : 2 ≤ t) (hw : 1 ≤ w ^ t) (h : e ^ t = w ^ t + 1) : False := by
  have hw1 : 1 ≤ w := by
    rcases Nat.eq_zero_or_pos w with rfl | hpos
    · rw [zero_pow (by omega)] at hw; omega
    · exact hpos
  have hwe : w + 1 ≤ e := by
    by_contra hc
    have : e ^ t ≤ w ^ t := Nat.pow_le_pow_left (by omega) t
    omega
  obtain ⟨s, rfl⟩ : ∃ s, t = s + 2 := ⟨t - 2, by omega⟩
  have h1 : (w + 1) ^ (s + 2) ≤ e ^ (s + 2) := Nat.pow_le_pow_left hwe _
  have h2 : w ^ s ≤ (w + 1) ^ s := Nat.pow_le_pow_left (by omega) _
  have h3 : 1 ≤ w ^ s := Nat.one_le_pow _ _ hw1
  have h4 : (w + 1) ^ (s + 2) = (w + 1) ^ s * (w + 1) ^ 2 := by ring
  have h5 : w ^ (s + 2) = w ^ s * w ^ 2 := by ring
  nlinarith

theorem F_irred {n : ℕ} (hn : 1 ≤ n) : Irreducible (F n) := by
  have hF0 := F_ne_zero hn
  have hn0 : n ≠ 0 := by omega
  refine ⟨?_, ?_⟩
  · intro hu
    have := natDegree_eq_zero_of_isUnit hu
    rw [F_natDegree hn] at this
    omega
  · intro g h hgh
    have hg0 : g ≠ 0 := by rintro rfl; simp at hgh; exact hF0 hgh
    have hh0 : h ≠ 0 := by rintro rfl; simp at hgh; exact hF0 hgh
    have hdeg : g.natDegree + h.natDegree = n := by
      rw [← natDegree_mul hg0 hh0, ← hgh, F_natDegree hn]
    have const_case : ∀ u v : ℤ[X], F n = u * v → u.natDegree = 0 → IsUnit u := by
      intro u v huv hu
      have hu' := eq_C_of_natDegree_eq_zero hu
      have huv' : F n = C (u.coeff 0) * v := by rw [← hu']; exact huv
      have h1 : (F n).coeff 0 = u.coeff 0 * v.coeff 0 := by rw [huv', coeff_C_mul]
      have h2 : (F n).coeff n = u.coeff 0 * v.coeff n := by rw [huv', coeff_C_mul]
      rw [F_coeff] at h1 h2
      have hn0' : ¬ (0 = n) := fun h => hn0 h.symm
      simp only [if_true, if_neg hn0, if_neg hn0', sub_zero, zero_sub] at h1 h2
      have d1 : u.coeff 0 ∣ (n : ℤ) + 1 := by
        have : u.coeff 0 ∣ -((n : ℤ) + 1) := ⟨v.coeff 0, by linarith⟩
        exact (dvd_neg).mp this
      have d2 : u.coeff 0 ∣ (n : ℤ) := ⟨v.coeff n, h2⟩
      have d3 : u.coeff 0 ∣ 1 := by
        have := dvd_sub d1 d2
        simpa using this
      rw [hu']
      exact Polynomial.isUnit_C.mpr (isUnit_of_dvd_one d3)
    by_cases hg : g.natDegree = 0
    · exact Or.inl (const_case g h hgh hg)
    by_cases hh : h.natDegree = 0
    · exact Or.inr (const_case h g (by rw [hgh, mul_comm]) hh)
    exfalso
    set d := g.natDegree with hd
    have hdpos : 0 < d := Nat.pos_of_ne_zero hg
    have hdlt : d < n := by omega
    have key := key_int hn g h hgh
    have hlc : g.leadingCoeff * h.leadingCoeff = (n : ℤ) := by
      rw [← leadingCoeff_mul, ← hgh, leadingCoeff, F_natDegree hn, F_coeff]
      simp [hn0]
    have hc0 : g.coeff 0 * h.coeff 0 = -((n : ℤ) + 1) := by
      rw [← mul_coeff_zero, ← hgh, F_coeff]
      have hn0' : ¬ (0 = n) := fun h => hn0 h.symm
      simp only [if_true, if_neg hn0']
      ring
    set A := g.leadingCoeff.natAbs
    set Cc := (g.coeff 0).natAbs
    have hkey : Cc ^ n * n ^ d = A ^ n * (n + 1) ^ d := by
      have := congrArg Int.natAbs key
      simp only [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_neg, Int.natAbs_one, one_pow,
        one_mul] at this
      have e1 : ((n : ℤ) + 1).natAbs = n + 1 := by omega
      have e2 : ((n : ℤ)).natAbs = n := Int.natAbs_natCast n
      rw [e1, e2] at this
      exact this
    have hAn : A ∣ n := by
      have : g.leadingCoeff ∣ (n : ℤ) := ⟨h.leadingCoeff, hlc.symm⟩
      have := Int.natAbs_dvd_natAbs.mpr this
      simpa using this
    have hCn : Cc ∣ n + 1 := by
      have : g.coeff 0 ∣ -((n : ℤ) + 1) := ⟨h.coeff 0, hc0.symm⟩
      have := Int.natAbs_dvd_natAbs.mpr this
      have e1 : (-((n : ℤ) + 1)).natAbs = n + 1 := by omega
      rw [e1] at this
      exact this
    have cop : Nat.Coprime n (n + 1) := by
      rw [Nat.coprime_self_add_right]; exact Nat.coprime_one_right _
    have copCA : Nat.Coprime Cc A :=
      Nat.Coprime.coprime_dvd_left hCn (Nat.Coprime.coprime_dvd_right hAn cop.symm)
    have hC : Cc ^ n = (n + 1) ^ d := by
      apply Nat.dvd_antisymm
      · have h1 : Cc ^ n ∣ A ^ n * (n + 1) ^ d := ⟨n ^ d, hkey.symm⟩
        exact (Nat.Coprime.pow n n copCA).dvd_of_dvd_mul_left h1
      · have h1 : (n + 1) ^ d ∣ Cc ^ n * n ^ d := ⟨A ^ n, by rw [hkey]; ring⟩
        exact (Nat.Coprime.pow d d cop.symm).dvd_of_dvd_mul_right h1
    have hA : A ^ n = n ^ d := by
      apply Nat.dvd_antisymm
      · have h1 : A ^ n ∣ Cc ^ n * n ^ d := ⟨(n + 1) ^ d, by rw [hkey]⟩
        exact (Nat.Coprime.pow n n copCA.symm).dvd_of_dvd_mul_left h1
      · have h1 : n ^ d ∣ A ^ n * (n + 1) ^ d := ⟨Cc ^ n, by rw [← hkey]; ring⟩
        exact (Nat.Coprime.pow d d cop).dvd_of_dvd_mul_right h1
    obtain ⟨e, he1, _⟩ := Nat.exists_eq_pow_of_pow_eq_pow (Or.inl hg) hC.symm
    obtain ⟨w, hw1, _⟩ := Nat.exists_eq_pow_of_pow_eq_pow (Or.inl hg) hA.symm
    have hgpos : 0 < Nat.gcd d n := Nat.gcd_pos_of_pos_left _ hdpos
    have hgle : Nat.gcd d n ≤ d := Nat.gcd_le_left _ hdpos
    have hmul : n / Nat.gcd d n * Nat.gcd d n = n := Nat.div_mul_cancel (Nat.gcd_dvd_right d n)
    have ht : 2 ≤ n / Nat.gcd d n := by
      by_contra hc
      have : n / Nat.gcd d n ≤ 1 := by omega
      have : n ≤ Nat.gcd d n := by nlinarith
      omega
    exact no_consec_pow e w _ ht (by rw [← hw1]; omega) (by rw [← he1, ← hw1])

end OMA.Aux293559

open Polynomial OMA.S_oeis_a293559 OMA.Aux293559 in
theorem OMA.solution : type_of% @OMA.S_oeis_a293559.main := by
  intro H n hn
  have hn0 : n ≠ 0 := by omega
  let f : Fin 2 → ℤ[X] := fun i => if i = 0 then X else F n
  have hf0 : f 0 = X := rfl
  have hf1 : f 1 = F n := rfl
  have hlcF : (F n).leadingCoeff = (n : ℤ) := by
    rw [leadingCoeff, F_natDegree hn, F_coeff]
    simp [hn0]
  have hevF : ∀ m : ℤ, (F n).eval m = (n : ℤ) * m ^ n - ((n : ℤ) + 1) := by
    intro m; simp [F]
  have h1 : ∀ i, Irreducible (f i) ∧ 0 < (f i).leadingCoeff := by
    intro i
    fin_cases i
    · simp only [Fin.zero_eta, hf0]
      exact ⟨irreducible_X, by simp⟩
    · simp only [Fin.mk_one, hf1]
      refine ⟨F_irred hn, ?_⟩
      rw [hlcF]; exact_mod_cast (by omega : 0 < n)
  have h2 : ∀ q : ℕ, q.Prime → ∃ m : ℤ, ¬ (q : ℤ) ∣ ∏ i, (f i).eval m := by
    intro q hq
    refine ⟨1, ?_⟩
    rw [Fin.prod_univ_two, hf0, hf1, hevF]
    simp only [eval_X, one_pow, mul_one, one_mul]
    have : (n : ℤ) - ((n : ℤ) + 1) = -1 := by ring
    rw [this]
    intro hd
    have := Int.natAbs_dvd_natAbs.mpr hd
    simp at this
    exact hq.one_lt.ne' this
  obtain ⟨m, hm⟩ := (H 2 f h1 h2).nonempty
  have hm0 := hm 0
  have hm1 := hm 1
  rw [hf0] at hm0
  rw [hf1, hevF] at hm1
  simp only [eval_X, Int.natAbs_natCast] at hm0
  obtain ⟨hpos, hprime⟩ := hm1
  refine ⟨m, hm0.2, ?_⟩
  have hm2 : 2 ≤ m := hm0.2.two_le
  have hmn : 1 ≤ m ^ n := Nat.one_le_pow _ _ (by omega)
  have hcast : ((n * (m ^ n - 1) - 1 : ℕ) : ℤ) = (n : ℤ) * (m : ℤ) ^ n - ((n : ℤ) + 1) := by
    have hge : 1 ≤ n * (m ^ n - 1) := by
      have : (0 : ℤ) < (n : ℤ) * (m : ℤ) ^ n - ((n : ℤ) + 1) := hpos
      have h3 : ((n * (m ^ n - 1) : ℕ) : ℤ) = (n : ℤ) * (m : ℤ) ^ n - n := by
        push_cast [Nat.cast_sub hmn]; ring
      omega
    push_cast [Nat.cast_sub hge, Nat.cast_sub hmn]
    ring
  have : ((n : ℤ) * (m : ℤ) ^ n - ((n : ℤ) + 1)).natAbs = n * (m ^ n - 1) - 1 := by
    rw [← hcast, Int.natAbs_natCast]
  rw [this] at hprime
  exact hprime

-- The statement statements/oeis-a293559.lean is now merged upstream; this proof was re-checked against it (tools/check.sh: accepted).
