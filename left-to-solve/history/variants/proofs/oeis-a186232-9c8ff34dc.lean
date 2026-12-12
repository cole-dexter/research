import OMAStatements.S_oeis_a186232

namespace A186232aux

open Finset Filter Topology

noncomputable def Pr (f : ℕ → ℕ → ℝ) (k : ℕ) : ℝ := ∏ i ∈ Icc 1 k, ∏ j ∈ Icc i k, f i j

lemma Pr_nonneg (f : ℕ → ℕ → ℝ) (hf : ∀ i j, 1 ≤ i → i ≤ j → 0 ≤ f i j) (k : ℕ) : 0 ≤ Pr f k := by
  unfold Pr
  apply prod_nonneg
  intro i hi
  apply prod_nonneg
  intro j hj
  exact hf i j (mem_Icc.mp hi).1 (mem_Icc.mp hj).1

lemma Pr_le (f g : ℕ → ℕ → ℝ) (hf : ∀ i j, 1 ≤ i → i ≤ j → 0 ≤ f i j)
    (hfg : ∀ i j, 1 ≤ i → i ≤ j → f i j ≤ g i j) (k : ℕ) : Pr f k ≤ Pr g k := by
  unfold Pr
  apply Finset.prod_le_prod
  · intro i hi
    apply prod_nonneg
    intro j hj
    exact hf i j (mem_Icc.mp hi).1 (mem_Icc.mp hj).1
  · intro i hi
    apply Finset.prod_le_prod
    · intro j hj
      exact hf i j (mem_Icc.mp hi).1 (mem_Icc.mp hj).1
    · intro j hj
      exact hfg i j (mem_Icc.mp hi).1 (mem_Icc.mp hj).1

lemma one_le_Pr (f : ℕ → ℕ → ℝ) (hf : ∀ i j, 1 ≤ i → i ≤ j → 1 ≤ f i j) (k : ℕ) : 1 ≤ Pr f k := by
  have h := Pr_le (fun _ _ => 1) f (fun _ _ _ _ => zero_le_one) hf k
  simpa [Pr] using h

lemma Pr_mul (f g : ℕ → ℕ → ℝ) (k : ℕ) :
    Pr (fun i j => f i j * g i j) k = Pr f k * Pr g k := by
  unfold Pr
  rw [← prod_mul_distrib]
  apply prod_congr rfl
  intro i _
  rw [prod_mul_distrib]

lemma Pr_congr (f g : ℕ → ℕ → ℝ) (h : ∀ i j, 1 ≤ i → i ≤ j → f i j = g i j) (k : ℕ) :
    Pr f k = Pr g k := by
  unfold Pr
  apply prod_congr rfl
  intro i hi
  apply prod_congr rfl
  intro j hj
  exact h i j (mem_Icc.mp hi).1 (mem_Icc.mp hj).1

lemma Pr_succ (f : ℕ → ℕ → ℝ) (k : ℕ) :
    Pr f (k + 1) = Pr f k * ∏ i ∈ Icc 1 (k + 1), f i (k + 1) := by
  unfold Pr
  have h1 : ∀ i ∈ Icc 1 (k + 1), ∏ j ∈ Icc i (k + 1), f i j
      = (∏ j ∈ Icc i k, f i j) * f i (k + 1) := by
    intro i hi
    rw [prod_Icc_succ_top (by have := (mem_Icc.mp hi).2; omega)]
  rw [prod_congr rfl h1, prod_mul_distrib]
  congr 1
  rw [prod_Icc_succ_top (by omega)]
  simp

lemma Pr_mono_k (f : ℕ → ℕ → ℝ) (hf : ∀ i j, 1 ≤ i → i ≤ j → 1 ≤ f i j) (k : ℕ) :
    Pr f k ≤ Pr f (k + 1) := by
  rw [Pr_succ]
  have h0 : 0 ≤ Pr f k := Pr_nonneg f (fun i j hi hij => le_trans zero_le_one (hf i j hi hij)) k
  have h1 : 1 ≤ ∏ i ∈ Icc 1 (k + 1), f i (k + 1) := by
    have := Finset.prod_le_prod (s := Icc 1 (k + 1)) (f := fun _ => (1 : ℝ))
      (g := fun i => f i (k + 1)) (fun _ _ => zero_le_one)
      (fun i hi => hf i (k + 1) (mem_Icc.mp hi).1 (mem_Icc.mp hi).2)
    simpa using this
  nlinarith

lemma telescope (i : ℕ) (hi : 1 ≤ i) (d : ℕ) :
    ∏ j ∈ Icc i (i + d), ((i : ℝ) + j) / ((i : ℝ) + j - 1) = (2 * i + d) / (2 * i - 1) := by
  have hpos : (1 : ℝ) ≤ i := by exact_mod_cast hi
  induction d with
  | zero =>
    simp
    ring_nf
  | succ d ih =>
    rw [show i + (d + 1) = (i + d) + 1 by ring, prod_Icc_succ_top (by omega), ih]
    push_cast
    have h1 : (2 * (i : ℝ) - 1) ≠ 0 := by linarith
    have h2 : ((i : ℝ) + (i + d + 1) - 1) ≠ 0 := by
      have : (0 : ℝ) ≤ d := Nat.cast_nonneg d
      linarith
    field_simp
    ring

noncomputable def R (k : ℕ) : ℝ := Pr (fun i j => ((i : ℝ) + j) / ((i : ℝ) + j - 1)) k

lemma R_le (k : ℕ) : R k ≤ (2 * (k : ℝ)) ^ k := by
  unfold R Pr
  have h : ∀ i ∈ Icc 1 k, ∏ j ∈ Icc i k, ((i : ℝ) + j) / ((i : ℝ) + j - 1) ≤ 2 * (k : ℝ) := by
    intro i hi
    obtain ⟨h1, h2⟩ := mem_Icc.mp hi
    have := telescope i h1 (k - i)
    rw [show i + (k - i) = k by omega] at this
    rw [this]
    have hi1 : (1 : ℝ) ≤ i := by exact_mod_cast h1
    have hik : (i : ℝ) ≤ k := by exact_mod_cast h2
    have hd : ((k - i : ℕ) : ℝ) = (k : ℝ) - i := by push_cast [Nat.cast_sub h2]; ring
    rw [hd, div_le_iff₀ (by linarith)]
    nlinarith
  calc ∏ i ∈ Icc 1 k, ∏ j ∈ Icc i k, ((i : ℝ) + j) / ((i : ℝ) + j - 1)
      ≤ ∏ i ∈ Icc 1 k, (2 * (k : ℝ)) := by
        apply Finset.prod_le_prod
        · intro i hi
          apply prod_nonneg
          intro j hj
          have hi1 : (1 : ℝ) ≤ i := by exact_mod_cast (mem_Icc.mp hi).1
          have : (0 : ℝ) ≤ j := Nat.cast_nonneg j
          apply div_nonneg <;> linarith
        · exact h
    _ = (2 * (k : ℝ)) ^ k := by simp

lemma one_le_R (k : ℕ) : 1 ≤ R k := by
  apply one_le_Pr
  intro i j hi hij
  have hi1 : (1 : ℝ) ≤ i := by exact_mod_cast hi
  have : (i : ℝ) ≤ j := by exact_mod_cast hij
  rw [le_div_iff₀ (by linarith)]
  linarith

end A186232aux

namespace A186232aux

open Finset Filter Topology OMA.S_oeis_a186232

noncomputable def fP (m : ℕ) (i j : ℕ) : ℝ := ((m : ℝ) + i + j) / ((i : ℝ) + j)
noncomputable def fQ (m : ℕ) (i j : ℕ) : ℝ := ((m : ℝ) + i + j - 1) / ((i : ℝ) + j - 1)

lemma T_eq (n k : ℕ) : T n k = if (n - k) % 2 = 0 then Pr (fP (n - k)) k else 0 := rfl

lemma b_eq (n : ℕ) : b n = ∑ k ∈ range (n + 1), Pr (fQ (n - k)) k := rfl

lemma one_le_fP (m i j : ℕ) (hi : 1 ≤ i) (_hij : i ≤ j) : 1 ≤ fP m i j := by
  unfold fP
  have hi1 : (1 : ℝ) ≤ i := by exact_mod_cast hi
  have : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  rw [le_div_iff₀ (by linarith)]
  linarith

lemma one_le_fQ (m i j : ℕ) (hi : 1 ≤ i) (hij : i ≤ j) : 1 ≤ fQ m i j := by
  unfold fQ
  have hi1 : (1 : ℝ) ≤ i := by exact_mod_cast hi
  have : (i : ℝ) ≤ j := by exact_mod_cast hij
  have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  rw [le_div_iff₀ (by linarith)]
  linarith

lemma fQ_mono (m m' i j : ℕ) (h : m ≤ m') (hi : 1 ≤ i) (hij : i ≤ j) : fQ m i j ≤ fQ m' i j := by
  unfold fQ
  have hi1 : (1 : ℝ) ≤ i := by exact_mod_cast hi
  have : (i : ℝ) ≤ j := by exact_mod_cast hij
  have : (m : ℝ) ≤ m' := by exact_mod_cast h
  apply div_le_div_of_nonneg_right _ (by linarith)
  linarith

lemma Q_succ (m k : ℕ) : Pr (fQ (m + 1)) k = Pr (fP m) k * R k := by
  unfold R
  rw [← Pr_mul]
  apply Pr_congr
  intro i j hi hij
  unfold fQ fP
  have hi1 : (1 : ℝ) ≤ i := by exact_mod_cast hi
  have : (i : ℝ) ≤ j := by exact_mod_cast hij
  have h1 : (i : ℝ) + j ≠ 0 := by linarith
  have h2 : (i : ℝ) + j - 1 ≠ 0 := by linarith
  push_cast
  field_simp
  ring

lemma Q_mono_m (m m' k : ℕ) (h : m ≤ m') : Pr (fQ m) k ≤ Pr (fQ m') k :=
  Pr_le _ _ (fun i j hi hij => le_trans zero_le_one (one_le_fQ m i j hi hij))
    (fun i j hi hij => fQ_mono m m' i j h hi hij) k

lemma Q_mono_k (m k : ℕ) : Pr (fQ m) k ≤ Pr (fQ m) (k + 1) :=
  Pr_mono_k _ (fun i j hi hij => one_le_fQ m i j hi hij) k

lemma P_nonneg (m k : ℕ) : 0 ≤ Pr (fP m) k :=
  Pr_nonneg _ (fun i j hi hij => le_trans zero_le_one (one_le_fP m i j hi hij)) k

lemma Q_nonneg (m k : ℕ) : 0 ≤ Pr (fQ m) k :=
  Pr_nonneg _ (fun i j hi hij => le_trans zero_le_one (one_le_fQ m i j hi hij)) k

lemma T_nonneg (n k : ℕ) : 0 ≤ T n k := by
  rw [T_eq]
  split_ifs
  · exact P_nonneg _ _
  · exact le_refl 0

lemma T_le_a (n k : ℕ) (hk : k ≤ n) : T n k ≤ a n := by
  unfold a
  exact single_le_sum (fun i _ => T_nonneg n i) (mem_range.mpr (by omega))

lemma one_le_a (n : ℕ) : 1 ≤ a n := by
  have h : T n n = Pr (fP 0) n := by
    rw [T_eq]; simp
  have := T_le_a n n le_rfl
  have h2 := one_le_Pr (fP 0) (fun i j hi hij => one_le_fP 0 i j hi hij) n
  linarith

lemma one_le_b (n : ℕ) : 1 ≤ b n := by
  rw [b_eq]
  have := single_le_sum (s := range (n + 1)) (f := fun k => Pr (fQ (n - k)) k)
    (fun k _ => Q_nonneg _ _) (mem_range.mpr (by omega : 0 < n + 1))
  simpa [Pr] using this

lemma a_le_b (n : ℕ) : a n ≤ b (n + 1) := by
  unfold a
  rw [b_eq, Finset.sum_range_succ _ (n + 1)]
  have h1 : ∑ k ∈ range (n + 1), T n k ≤ ∑ k ∈ range (n + 1), Pr (fQ (n + 1 - k)) k := by
    apply sum_le_sum
    intro k hk
    have hk' : k ≤ n := by have := mem_range.mp hk; omega
    rw [T_eq]
    split_ifs
    · rw [show n + 1 - k = (n - k) + 1 by omega, Q_succ]
      have := one_le_R k
      have := P_nonneg (n - k) k
      nlinarith
    · exact Q_nonneg _ _
  have h2 := Q_nonneg (n + 1 - (n + 1)) (n + 1)
  linarith

lemma R_le' (k N : ℕ) (hk : k ≤ N) : R k ≤ (2 * (N : ℝ)) ^ N := by
  have h1 := R_le k
  have hkN : (k : ℝ) ≤ N := by exact_mod_cast hk
  rcases Nat.eq_zero_or_pos N with hN | hN
  · subst hN
    have : k = 0 := by omega
    subst this
    simpa using h1
  have hN1 : (1 : ℝ) ≤ 2 * N := by
    have : (1 : ℝ) ≤ N := by exact_mod_cast hN
    linarith
  calc R k ≤ (2 * (k : ℝ)) ^ k := h1
    _ ≤ (2 * (N : ℝ)) ^ k := by
        apply pow_le_pow_left₀ (by positivity) (by linarith)
    _ ≤ (2 * (N : ℝ)) ^ N := pow_le_pow_right₀ hN1 hk

lemma b_le_a (n : ℕ) : b n ≤ (2 * ((n : ℝ) + 1)) ^ (n + 2) * a (n + 1) := by
  set M : ℝ := (2 * (((n + 1 : ℕ) : ℝ))) ^ (n + 1) with hM
  have hM0 : 0 ≤ M := by positivity
  have ha0 : 0 ≤ a (n + 1) := le_trans zero_le_one (one_le_a _)
  have key : ∀ k ∈ range (n + 1), Pr (fQ (n - k)) k ≤ M * a (n + 1) := by
    intro k hk
    have hk' : k ≤ n := by have := mem_range.mp hk; omega
    rcases Nat.mod_two_eq_zero_or_one (n + 1 - k) with h | h
    · have hT : T (n + 1) k = Pr (fP (n + 1 - k)) k := by rw [T_eq, if_pos h]
      have e1 : Pr (fQ (n - k)) k ≤ Pr (fQ (n + 1 - k + 1)) k := Q_mono_m _ _ _ (by omega)
      rw [Q_succ, ← hT] at e1
      have hR := R_le' k (n + 1) (by omega)
      have hTa := T_le_a (n + 1) k (by omega)
      have hT0 := T_nonneg (n + 1) k
      have := one_le_R k
      calc Pr (fQ (n - k)) k ≤ T (n + 1) k * R k := e1
        _ ≤ a (n + 1) * M := mul_le_mul hTa hR (by linarith) ha0
        _ = M * a (n + 1) := by ring
    · have h' : (n + 1 - (k + 1)) % 2 = 0 := by omega
      have hT : T (n + 1) (k + 1) = Pr (fP (n - k)) (k + 1) := by
        rw [T_eq, if_pos h', show n + 1 - (k + 1) = n - k by omega]
      have e1 : Pr (fQ (n - k)) k ≤ Pr (fQ (n - k + 1)) (k + 1) :=
        le_trans (Q_mono_k _ _) (Q_mono_m _ _ _ (by omega))
      rw [Q_succ, ← hT] at e1
      have hR := R_le' (k + 1) (n + 1) (by omega)
      have hTa := T_le_a (n + 1) (k + 1) (by omega)
      have := one_le_R (k + 1)
      calc Pr (fQ (n - k)) k ≤ T (n + 1) (k + 1) * R (k + 1) := e1
        _ ≤ a (n + 1) * M := mul_le_mul hTa hR (by linarith) ha0
        _ = M * a (n + 1) := by ring
  rw [b_eq]
  calc ∑ k ∈ range (n + 1), Pr (fQ (n - k)) k ≤ ∑ k ∈ range (n + 1), M * a (n + 1) :=
        sum_le_sum key
    _ = ((n : ℝ) + 1) * M * a (n + 1) := by simp; ring
    _ ≤ (2 * ((n : ℝ) + 1)) * M * a (n + 1) := by
        have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
        have := mul_nonneg hM0 ha0
        nlinarith
    _ = (2 * ((n : ℝ) + 1)) ^ (n + 2) * a (n + 1) := by
        rw [hM]; push_cast; ring

end A186232aux

namespace A186232aux

open Finset Filter Topology

noncomputable def D (n : ℕ) : ℝ := (2 * ((n : ℝ) + 1)) ^ (n + 2)

lemma one_le_D (n : ℕ) : 1 ≤ D n := by
  unfold D
  apply one_le_pow₀
  have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  linarith

lemma eps_tendsto : Tendsto (fun n : ℕ => Real.log (D n) / (n : ℝ) ^ 2) atTop (𝓝 0) := by
  have hg : Tendsto (fun n : ℕ => Real.log (2 * ((n : ℝ) + 1)) / (2 * ((n : ℝ) + 1)))
      atTop (𝓝 0) := by
    have h := Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
    have hx : Tendsto (fun n : ℕ => 2 * ((n : ℝ) + 1)) atTop atTop := by
      apply Tendsto.const_mul_atTop (by norm_num)
      exact tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
    have := h.comp hx
    refine this.congr' ?_
    filter_upwards with n
    simp [Function.comp]
  have hg12 := hg.const_mul 12
  rw [mul_zero] at hg12
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hg12
  · filter_upwards with n
    have := one_le_D n
    have : 0 ≤ Real.log (D n) := Real.log_nonneg this
    positivity
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    unfold D
    rw [Real.log_pow]
    have hL : 0 ≤ Real.log (2 * ((n : ℝ) + 1)) := Real.log_nonneg (by linarith)
    rw [div_le_iff₀ (by positivity), mul_div_assoc', div_mul_eq_mul_div,
      le_div_iff₀ (by positivity)]
    push_cast
    have : ((n : ℝ) + 2) * (2 * ((n : ℝ) + 1)) ≤ 12 * (n : ℝ) ^ 2 := by nlinarith
    nlinarith

lemma ratio1 : Tendsto (fun n : ℕ => ((n : ℝ) + 1) ^ 2 / (n : ℝ) ^ 2) atTop (𝓝 1) := by
  have h : Tendsto (fun n : ℕ => (1 + 1 / (n : ℝ)) ^ 2) atTop (𝓝 ((1 + 0) ^ 2)) :=
    ((tendsto_const_nhds.add tendsto_one_div_atTop_nhds_zero_nat).pow 2)
  norm_num at h
  apply h.congr'
  filter_upwards [eventually_ge_atTop 1] with n hn
  have : (n : ℝ) ≠ 0 := by have : (1 : ℝ) ≤ n := by exact_mod_cast hn
                           linarith
  field_simp

lemma ratio2 : Tendsto (fun n : ℕ => (n : ℝ) ^ 2 / ((n : ℝ) + 1) ^ 2) atTop (𝓝 1) := by
  have h : Tendsto (fun n : ℕ => ((n : ℝ) / ((n : ℝ) + 1)) ^ 2) atTop (𝓝 (1 ^ 2)) :=
    (tendsto_natCast_div_add_atTop (1 : ℝ)).pow 2
  norm_num at h
  apply h.congr'
  filter_upwards with n
  rw [div_pow]

lemma squeeze (lu lv lD : ℕ → ℝ) (L : ℝ) (h1 : ∀ n, lu n ≤ lD n + lv (n + 1))
    (h2 : ∀ n, lv n ≤ lD n + lu (n + 1))
    (hD : Tendsto (fun n : ℕ => lD n / (n : ℝ) ^ 2) atTop (𝓝 0))
    (hv : Tendsto (fun n : ℕ => lv n / (n : ℝ) ^ 2) atTop (𝓝 L)) :
    Tendsto (fun n : ℕ => lu n / (n : ℝ) ^ 2) atTop (𝓝 L) := by
  have hv1 : Tendsto (fun n : ℕ => lv (n + 1) / ((n : ℝ) + 1) ^ 2) atTop (𝓝 L) := by
    have := (tendsto_add_atTop_iff_nat 1).mpr hv
    simpa using this
  -- upper bound sequence
  set U : ℕ → ℝ := fun n => lD n / (n : ℝ) ^ 2 +
    lv (n + 1) / ((n : ℝ) + 1) ^ 2 * (((n : ℝ) + 1) ^ 2 / (n : ℝ) ^ 2) with hU
  have hUt : Tendsto U atTop (𝓝 L) := by
    have := hD.add (hv1.mul ratio1)
    simpa using this
  have hUle : ∀ n, 1 ≤ n → lu n / (n : ℝ) ^ 2 ≤ U n := by
    intro n hn
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have e : U n = (lD n + lv (n + 1)) / (n : ℝ) ^ 2 := by
      rw [hU]
      have : (n : ℝ) + 1 ≠ 0 := by linarith
      have : (n : ℝ) ≠ 0 := by linarith
      field_simp
    rw [e]
    exact div_le_div_of_nonneg_right (h1 n) (by positivity)
  set W : ℕ → ℝ := fun n => (lv n / (n : ℝ) ^ 2 - lD n / (n : ℝ) ^ 2) *
    ((n : ℝ) ^ 2 / ((n : ℝ) + 1) ^ 2) with hW
  have hWt : Tendsto W atTop (𝓝 L) := by
    have := (hv.sub hD).mul ratio2
    simpa using this
  have hWle : ∀ n, 1 ≤ n → W n ≤ lu (n + 1) / ((n : ℝ) + 1) ^ 2 := by
    intro n hn
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have e : W n = (lv n - lD n) / ((n : ℝ) + 1) ^ 2 := by
      rw [hW]
      have : (n : ℝ) + 1 ≠ 0 := by linarith
      have : (n : ℝ) ≠ 0 := by linarith
      field_simp
    rw [e]
    apply div_le_div_of_nonneg_right _ (by positivity)
    linarith [h2 n]
  have hU1 : Tendsto (fun n => U (n + 1)) atTop (𝓝 L) := (tendsto_add_atTop_iff_nat 1).mpr hUt
  have hsh : Tendsto (fun n : ℕ => lu (n + 1) / (((n + 1 : ℕ) : ℝ)) ^ 2) atTop (𝓝 L) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hWt hU1
    · filter_upwards [eventually_ge_atTop 1] with n hn
      have := hWle n hn
      push_cast
      exact this
    · filter_upwards with n
      exact hUle (n + 1) (by omega)
  exact (tendsto_add_atTop_iff_nat 1).mp hsh

lemma dir (u v : ℕ → ℝ) (hu : ∀ n, 1 ≤ u n) (hv : ∀ n, 1 ≤ v n)
    (h1 : ∀ n, u n ≤ D n * v (n + 1)) (h2 : ∀ n, v n ≤ D n * u (n + 1)) (c : ℝ)
    (hc : Tendsto (fun n : ℕ => v n ^ ((1 : ℝ) / (n : ℝ) ^ 2)) atTop (𝓝 c)) :
    Tendsto (fun n : ℕ => u n ^ ((1 : ℝ) / (n : ℝ) ^ 2)) atTop (𝓝 c) := by
  have hc1 : 1 ≤ c := by
    apply ge_of_tendsto' hc
    intro n
    exact Real.one_le_rpow (hv n) (by positivity)
  have hlog : Tendsto (fun n : ℕ => Real.log (v n) / (n : ℝ) ^ 2) atTop (𝓝 (Real.log c)) := by
    have := ((Real.continuousAt_log (by linarith)).tendsto).comp hc
    apply this.congr'
    filter_upwards with n
    simp only [Function.comp]
    rw [Real.log_rpow (by linarith [hv n])]
    ring
  have hu' := squeeze (fun n => Real.log (u n)) (fun n => Real.log (v n))
    (fun n => Real.log (D n)) (Real.log c)
    (fun n => by
      have := hu n; have := hv (n + 1); have := one_le_D n
      rw [← Real.log_mul (by linarith) (by linarith)]
      exact Real.log_le_log (by linarith) (h1 n))
    (fun n => by
      have := hv n; have := hu (n + 1); have := one_le_D n
      rw [← Real.log_mul (by linarith) (by linarith)]
      exact Real.log_le_log (by linarith) (h2 n))
    eps_tendsto hlog
  have := (Real.continuous_exp.tendsto _).comp hu'
  rw [Real.exp_log (by linarith)] at this
  apply this.congr'
  filter_upwards with n
  simp only [Function.comp]
  rw [Real.rpow_def_of_pos (by linarith [hu n])]
  ring_nf

end A186232aux

open A186232aux in
open OMA.S_oeis_a186232 in
theorem OMA.solution : type_of% @OMA.S_oeis_a186232.main := by
  intro c
  have hab : ∀ n, a n ≤ D n * b (n + 1) := by
    intro n
    have := a_le_b n; have := one_le_D n; have := one_le_b (n + 1)
    nlinarith
  have hba : ∀ n, b n ≤ D n * a (n + 1) := fun n => b_le_a n
  constructor
  · exact dir b a one_le_b one_le_a hba hab c
  · exact dir a b one_le_a one_le_b hab hba c
