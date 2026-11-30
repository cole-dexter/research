import OMAStatements.S_oeis_a189888

namespace OMA.Aux_oeis_a189888

open OMA.S_oeis_a189888

theorem records_infinite (f : ℕ → ℕ) (hf : ∀ n, 1 ≤ n → n < f n) :
    {v | ∃ m : ℕ, 1 ≤ m ∧ f m = v ∧ ∀ k : ℕ, m < k → f m < f k}.Infinite := by
  classical
  apply Set.infinite_of_forall_exists_gt
  intro a
  have hex : ∃ v, ∃ m, a + 1 ≤ m ∧ f m = v := ⟨f (a + 1), a + 1, le_refl _, rfl⟩
  obtain ⟨m0, hm0, hfm0⟩ := Nat.find_spec hex
  have hmin : ∀ m, a + 1 ≤ m → Nat.find hex ≤ f m := fun m hm => Nat.find_min' hex ⟨m, hm, rfl⟩
  have hm0le : m0 ≤ Nat.find hex := by have := hf m0 (by omega); omega
  have hP := Nat.findGreatest_spec (P := fun m => a + 1 ≤ m ∧ f m = Nat.find hex) hm0le
    ⟨hm0, hfm0⟩
  refine ⟨Nat.find hex, ⟨Nat.findGreatest (fun m => a + 1 ≤ m ∧ f m = Nat.find hex)
    (Nat.find hex), by omega, hP.2, ?_⟩, ?_⟩
  · intro k hk
    rw [hP.2]
    have h1 := hmin k (by omega)
    rcases Nat.lt_or_eq_of_le h1 with h | h
    · exact h
    · exfalso
      have hkle : k ≤ Nat.find hex := by have := hf k (by omega); omega
      have := Nat.le_findGreatest (P := fun m => a + 1 ≤ m ∧ f m = Nat.find hex) hkle
        ⟨by omega, h.symm⟩
      omega
  · have := hf (Nat.findGreatest (fun m => a + 1 ≤ m ∧ f m = Nat.find hex) (Nat.find hex))
      (by omega)
    omega


theorem exists_good (hD : Dickson) (n : ℕ) (hn : 1 ≤ n) :
    ∃ p : ℕ, p.Prime ∧ (p - 6 * n).Prime ∧ (p + 6 * n).Prime ∧
      ∀ k : ℕ, 0 < k → k < n → ¬ ((p - 6 * k).Prime ∧ (p + 6 * k).Prime) := by
  classical
  set s : ℕ → ℕ := fun k => if k = 0 then 6 else Nat.nth Nat.Prime (12 * n + k) with hs_def
  set a : ℕ → ℕ := fun k => if k = 0 then 1 else s k - 6 * k with ha_def
  have hs0 : s 0 = 6 := by simp [hs_def]
  have hsk : ∀ k, k ≠ 0 → s k = Nat.nth Nat.Prime (12 * n + k) := by
    intro k hk; simp [hs_def, hk]
  have hs_prime : ∀ k, k ≠ 0 → (s k).Prime := by
    intro k hk; rw [hsk k hk]; exact Nat.prime_nth_prime _
  have hs_big : ∀ k, k ≠ 0 → 12 * n + k + 2 ≤ s k := by
    intro k hk; rw [hsk k hk]; exact Nat.add_two_le_nth_prime _
  have hs_ne : ∀ i ∈ Finset.range n, s i ≠ 0 := by
    intro i _
    by_cases hi : i = 0
    · rw [hi, hs0]; norm_num
    · exact (hs_prime i hi).ne_zero
  have hcop6 : ∀ j, j ≠ 0 → Nat.Coprime 6 (s j) := by
    intro j hj
    apply Nat.Coprime.symm
    apply (Nat.Prime.coprime_iff_not_dvd (hs_prime j hj)).2
    intro h
    have := Nat.le_of_dvd (by norm_num) h
    have := hs_big j hj
    omega
  have hpp : Set.Pairwise (Finset.range n : Set ℕ) (Function.onFun Nat.Coprime s) := by
    intro i _ j _ hij
    show Nat.Coprime (s i) (s j)
    by_cases hi : i = 0
    · rw [hi, hs0]; exact hcop6 j (by omega)
    by_cases hj : j = 0
    · rw [hj, hs0]; exact (hcop6 i hi).symm
    rw [Nat.coprime_primes (hs_prime i hi) (hs_prime j hj), hsk i hi, hsk j hj]
    intro h
    have := Nat.nth_injective Nat.infinite_setOfPred_prime h
    omega
  obtain ⟨c, hc⟩ := Nat.chineseRemainderOfFinset a s (Finset.range n) hs_ne hpp
  have hc0 : c % 6 = 1 := by
    have := hc 0 (Finset.mem_range.2 (by omega))
    simp only [ha_def, hs0] at this
    exact this
  have hck : ∀ k, k ≠ 0 → k < n → s k ∣ c + 6 * k := by
    intro k hk hkn
    have h1 := hc k (Finset.mem_range.2 hkn)
    have h2 : a k = s k - 6 * k := by simp [ha_def, hk]
    rw [h2] at h1
    have h3 := Nat.ModEq.add_right (6 * k) h1
    have hb := hs_big k hk
    have h4 : s k - 6 * k + 6 * k = s k := by omega
    rw [h4] at h3
    exact (Nat.modEq_zero_iff_dvd).1 (h3.trans (Nat.modEq_zero_iff_dvd.2 dvd_rfl))
  set M : ℕ := ∏ i ∈ Finset.range n, s i with hM_def
  have hMpos : 0 < M := Finset.prod_pos (fun i hi => Nat.pos_of_ne_zero (hs_ne i hi))
  have h6M : 6 ∣ M := by
    have := Finset.dvd_prod_of_mem s (Finset.mem_range.2 (show 0 < n by omega))
    rw [hs0] at this
    exact this
  have hsM : ∀ k, k < n → s k ∣ M := fun k hk => Finset.dvd_prod_of_mem s (Finset.mem_range.2 hk)
  set b : Fin 3 → ℤ := ![(c : ℤ) - 6 * n, (c : ℤ), (c : ℤ) + 6 * n] with hb_def
  have hlocal : ∀ q : ℕ, q.Prime → ∃ x : ℤ, ∀ i, ¬ ((q : ℤ) ∣ (fun _ => (M : ℤ)) i * x + b i) := by
    intro q hq
    by_cases hqM : q ∣ M
    · refine ⟨0, ?_⟩
      obtain ⟨i, hi, hqi⟩ := (Prime.dvd_finsetProd_iff hq.prime s).1 hqM
      have hin : i < n := Finset.mem_range.1 hi
      intro j
      simp only [mul_zero, zero_add]
      by_cases hi0 : i = 0
      · rw [hi0, hs0] at hqi
        have h23 : q = 2 ∨ q = 3 := by
          have h1 := Nat.le_of_dvd (by norm_num) hqi
          have h2 := hq.two_le
          interval_cases q <;> first | omega | (exfalso; norm_num at hq)
        rcases h23 with rfl | rfl <;> fin_cases j <;> simp [hb_def] <;> omega
      · have hqs : q = s i := (Nat.prime_dvd_prime_iff_eq hq (hs_prime i hi0)).1 hqi
        have hdvd : (s i : ℤ) ∣ (c : ℤ) + 6 * i := by
          have := Int.natCast_dvd_natCast.2 (hck i hi0 hin)
          push_cast at this
          exact this
        have hbig := hs_big i hi0
        subst hqs
        intro hcon
        have hd := dvd_sub hdvd hcon
        fin_cases j
        · simp [hb_def] at hd
          have h2 : (s i : ℤ) ∣ 6 * i + 6 * n := hd
          have := Int.le_of_dvd (by omega) h2
          omega
        · simp [hb_def] at hd
          have h2 : (s i : ℤ) ∣ 6 * i := hd
          have := Int.le_of_dvd (by omega) h2
          omega
        · simp [hb_def] at hd
          have h2 : (s i : ℤ) ∣ 6 * n - 6 * i := by
            rw [show (6 : ℤ) * n - 6 * i = -(6 * i - 6 * n) by ring, dvd_neg]
            exact hd
          have := Int.le_of_dvd (by omega) h2
          omega
    · by_contra hcon
      push Not at hcon
      choose g hg using fun x : Fin 4 => hcon ((x : ℕ) : ℤ)
      obtain ⟨x1, x2, hne, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt g (by simp)
      have h1 := hg x1
      have h2 := hg x2
      rw [heq] at h1
      have h3 := dvd_sub h1 h2
      have h4 : (q : ℤ) ∣ (M : ℤ) * (((x1 : ℕ) : ℤ) - ((x2 : ℕ) : ℤ)) := by
        have e : (M : ℤ) * ((x1 : ℕ) : ℤ) + b (g x2) - ((M : ℤ) * ((x2 : ℕ) : ℤ) + b (g x2)) =
            (M : ℤ) * (((x1 : ℕ) : ℤ) - ((x2 : ℕ) : ℤ)) := by ring
        rw [e] at h3; exact h3
      rcases (Nat.prime_iff_prime_int.mp hq).dvd_or_dvd h4 with h5 | h5
      · exact hqM (Int.natCast_dvd_natCast.1 h5)
      · apply hqM
        have hd6 : ((x1 : ℕ) : ℤ) - ((x2 : ℕ) : ℤ) ∣ 6 := by
          fin_cases x1 <;> fin_cases x2 <;> simp at hne ⊢
        exact (Int.natCast_dvd_natCast.1 ((h5.trans hd6).trans (by exact_mod_cast h6M)))
  have hinf := hD 3 (fun _ => (M : ℤ)) b (by norm_num) (fun _ => by exact_mod_cast hMpos) hlocal
  obtain ⟨x, hx0, hx⟩ := hinf.nonempty
  obtain ⟨y, hy⟩ : ∃ y, y = M * x := ⟨_, rfl⟩
  have hyc : (M : ℤ) * (x : ℤ) = (y : ℤ) := by rw [hy]; push_cast; ring
  have h0 := hx 0
  have h1 := hx 1
  have h2 := hx 2
  simp only [hb_def, hyc] at h0 h1 h2
  simp at h0 h1 h2
  have hMy : M ≤ y := by rw [hy]; exact Nat.le_mul_of_pos_right M hx0
  have e0 : ((y : ℤ) + ((c : ℤ) - 6 * n)).toNat = y + c - 6 * n := by omega
  have e1 : ((y : ℤ) + (c : ℤ)).toNat = y + c := by omega
  have e2 : ((y : ℤ) + ((c : ℤ) + 6 * n)).toNat = y + c + 6 * n := by omega
  rw [e0] at h0
  rw [e1] at h1
  rw [e2] at h2
  refine ⟨y + c, h1, h0, by rw [add_assoc] at h2 ⊢; exact h2, ?_⟩
  rintro k hk hkn ⟨_, hpk⟩
  have hdiv : s k ∣ y + c + 6 * k := by
    have hyk : s k ∣ y := by rw [hy]; exact Dvd.dvd.mul_right (hsM k hkn) x
    have := Nat.dvd_add hyk (hck k (by omega) hkn)
    rw [← add_assoc] at this
    exact this
  have heq := (Nat.prime_dvd_prime_iff_eq (hs_prime k (by omega)) hpk).1 hdiv
  have hle : s k ≤ M := Nat.le_of_dvd hMpos (hsM k hkn)
  omega

theorem A139602_gt (hD : Dickson) (n : ℕ) (hn : 1 ≤ n) : n < A139602 n := by
  obtain ⟨p, hp⟩ := exists_good hD n hn
  have hne : Set.Nonempty {p : ℕ | p.Prime ∧ (p - 6 * n).Prime ∧ (p + 6 * n).Prime ∧
      ∀ k : ℕ, 0 < k → k < n → ¬ ((p - 6 * k).Prime ∧ (p + 6 * k).Prime)} := ⟨p, hp⟩
  have hmem := Nat.sInf_mem hne
  have h2 := hmem.2.1.two_le
  unfold A139602
  omega

end OMA.Aux_oeis_a189888

open OMA.S_oeis_a189888 in
theorem OMA.solution : type_of% @OMA.S_oeis_a189888.main := by
  intro hD
  exact OMA.Aux_oeis_a189888.records_infinite A139602
    (fun n hn => OMA.Aux_oeis_a189888.A139602_gt hD n hn)

-- The statement statements/oeis-a189888.lean is now merged upstream; this proof was re-checked against it (tools/check.sh: accepted).
