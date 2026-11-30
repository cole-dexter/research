import OMAStatements.S_oeis_a293636

namespace OMA.P293636
open OMA.S_oeis_a293636 Real Filter Topology
open scoped goldenRatio

lemma tab_length (N : ℕ) : (tab N).length = N := by
  induction N with
  | zero => rfl
  | succ N ih => simp [tab, ih]

lemma tab_getD (N : ℕ) : ∀ i < N, (tab N).getD i 0 = a i := by
  induction N with
  | zero => intro i hi; omega
  | succ N ih =>
    intro i hi
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h | h
    · simp only [tab]
      rw [List.getD_append _ _ _ _ (by rw [tab_length]; exact h)]
      exact ih i h
    · subst h; rfl

lemma a_eq_step (n : ℕ) : a n = step (tab n) n := by
  unfold a
  simp only [tab]
  rw [List.getD_append_right _ _ _ _ (by rw [tab_length])]
  simp [tab_length]

lemma a_rec (n : ℕ) (hn : 3 ≤ n) :
    a n = (∑ i ∈ (n - 1).divisors, a i) + ∑ j ∈ (n - 2).divisors, a j := by
  rw [a_eq_step]
  unfold step
  rw [if_neg (by omega), if_neg (by omega)]
  congr 1
  · apply Finset.sum_congr rfl
    intro i hi
    exact tab_getD n i (by have := Nat.divisor_le hi; omega)
  · apply Finset.sum_congr rfl
    intro i hi
    exact tab_getD n i (by have := Nat.divisor_le hi; omega)

lemma sum_div (f : ℕ → ℕ) {m : ℕ} (hm : m ≠ 0) :
    ∑ i ∈ m.divisors, f i = f m + ∑ i ∈ m.properDivisors, f i := by
  rw [← Nat.cons_self_properDivisors hm, Finset.sum_cons]

/-- The error term. -/
def e (n : ℕ) : ℕ := (∑ i ∈ (n - 1).properDivisors, a i) + ∑ j ∈ (n - 2).properDivisors, a j

lemma a_rec2 (n : ℕ) (hn : 3 ≤ n) : a n = a (n - 1) + a (n - 2) + e n := by
  rw [a_rec n hn, sum_div _ (by omega), sum_div _ (by omega)]
  unfold e
  ring

lemma pd_le {m i : ℕ} (h : i ∈ m.properDivisors) : i ≤ m / 2 := by
  rw [Nat.mem_properDivisors] at h
  obtain ⟨⟨k, rfl⟩, hlt⟩ := h
  have hk : 2 ≤ k := by
    rcases k with _ | _ | k
    · simp at hlt
    · simp at hlt
    · omega
  rw [Nat.le_div_iff_mul_le (by norm_num)]
  exact Nat.mul_le_mul_left i hk

lemma geom2 (t : ℕ) : ∑ i ∈ Finset.range t, 2 ^ i + 1 = 2 ^ t := by
  induction t with
  | zero => simp
  | succ t ih => rw [Finset.sum_range_succ, pow_succ]; omega

lemma pd_sum_le (m : ℕ) (g : ℕ → ℕ) (hg : ∀ i, i < m → g i ≤ 2 ^ i) :
    ∑ i ∈ m.properDivisors, g i < 2 ^ (m / 2 + 1) := by
  calc ∑ i ∈ m.properDivisors, g i ≤ ∑ i ∈ m.properDivisors, 2 ^ i := by
        apply Finset.sum_le_sum
        intro i hi
        exact hg i (Nat.mem_properDivisors.mp hi).2
    _ ≤ ∑ i ∈ Finset.range (m / 2 + 1), 2 ^ i := by
        apply Finset.sum_le_sum_of_subset
        intro i hi
        rw [Finset.mem_range]
        have := pd_le hi
        omega
    _ < 2 ^ (m / 2 + 1) := by have := geom2 (m / 2 + 1); omega

lemma a_le (n : ℕ) : a n ≤ 2 ^ n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases hn : n ≤ 8
    · interval_cases n <;> decide +kernel
    · rw [a_rec2 n (by omega)]
      have h1 := ih (n - 1) (by omega)
      have h2 := ih (n - 2) (by omega)
      have h3 := pd_sum_le (n - 1) a (fun i hi => ih i (by omega))
      have h4 := pd_sum_le (n - 2) a (fun i hi => ih i (by omega))
      have h5 : 2 ^ ((n - 1) / 2 + 1) ≤ 2 ^ (n - 3) :=
        Nat.pow_le_pow_right (by norm_num) (by omega)
      have h6 : 2 ^ ((n - 2) / 2 + 1) ≤ 2 ^ (n - 3) :=
        Nat.pow_le_pow_right (by norm_num) (by omega)
      have h7 : 2 ^ n = 2 ^ (n - 1) + 2 ^ (n - 2) + 2 ^ (n - 3) + 2 ^ (n - 3) := by
        obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
        simp only [Nat.add_sub_cancel, show m + 3 - 1 = m + 2 by omega,
          show m + 3 - 2 = m + 1 by omega]
        ring
      unfold e
      omega

lemma e_le (n : ℕ) : e n ≤ 4 * 2 ^ (n / 2) := by
  have h3 := pd_sum_le (n - 1) a (fun i _ => a_le i)
  have h4 := pd_sum_le (n - 2) a (fun i _ => a_le i)
  have h5 : 2 ^ ((n - 1) / 2 + 1) ≤ 2 * 2 ^ (n / 2) := by
    rw [← pow_succ']; exact Nat.pow_le_pow_right (by norm_num) (by omega)
  have h6 : 2 ^ ((n - 2) / 2 + 1) ≤ 2 * 2 ^ (n / 2) := by
    rw [← pow_succ']; exact Nat.pow_le_pow_right (by norm_num) (by omega)
  unfold e
  omega


lemma sqrt2_bounds : (1.41 : ℝ) ≤ √2 ∧ √2 ≤ 1.4143 := by
  constructor
  · rw [Real.le_sqrt (by norm_num)] <;> norm_num
  · rw [Real.sqrt_le_left (by norm_num)]; norm_num

lemma phi_bounds : (1.618 : ℝ) ≤ φ ∧ φ ≤ 1.6181 := by
  have h5 : (2.236 : ℝ) ≤ √5 ∧ √5 ≤ 2.2362 := by
    constructor
    · rw [Real.le_sqrt (by norm_num)] <;> norm_num
    · rw [Real.sqrt_le_left (by norm_num)]; norm_num
  unfold goldenRatio
  constructor <;> linarith [h5.1, h5.2]

/-- Real version of the terms. -/
noncomputable def A (n : ℕ) : ℝ := (a n : ℝ)
noncomputable def E (n : ℕ) : ℝ := (e n : ℝ)

lemma A_rec (m : ℕ) : A (m + 3) = A (m + 2) + A (m + 1) + E (m + 3) := by
  have := a_rec2 (m + 3) (by omega)
  simp only [show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega] at this
  unfold A E
  rw [this]; push_cast; ring

lemma E_nonneg (n : ℕ) : 0 ≤ E n := by unfold E; positivity

lemma E_le (n : ℕ) : E n ≤ 4 * √2 ^ n := by
  have h := e_le n
  have h1 : E n ≤ 4 * (2 : ℝ) ^ (n / 2) := by
    unfold E; exact_mod_cast h
  have h2 : (2 : ℝ) ^ (n / 2) ≤ √2 ^ n := by
    have hs : √2 ^ n = (2 : ℝ) ^ (n / 2) * √2 ^ (n % 2) := by
      conv_lhs => rw [← Nat.div_add_mod n 2, pow_add, pow_mul]
      rw [Real.sq_sqrt (by norm_num)]
    rw [hs]
    have : (1 : ℝ) ≤ √2 ^ (n % 2) := one_le_pow₀ (by linarith [sqrt2_bounds.1])
    have : (0 : ℝ) ≤ 2 ^ (n / 2) := by positivity
    nlinarith
  linarith

noncomputable def r : ℝ := √2 / φ

lemma r_nonneg : 0 ≤ r := by unfold r; have := goldenRatio_pos; positivity

lemma r_le : r ≤ 7 / 8 := by
  unfold r
  rw [div_le_iff₀ goldenRatio_pos]
  linarith [sqrt2_bounds.2, phi_bounds.1]

lemma E_div_le (n : ℕ) : E n / φ ^ n ≤ 4 * r ^ n := by
  rw [div_le_iff₀ (pow_pos goldenRatio_pos n), r, div_pow, mul_assoc,
    div_mul_cancel₀ _ (pow_ne_zero n goldenRatio_ne_zero)]
  exact E_le n

noncomputable def u (m : ℕ) : ℝ := A (m + 1) - ψ * A m
noncomputable def z (m : ℕ) : ℝ := A (m + 1) - φ * A m

lemma u_rec (m : ℕ) : u (m + 2) = φ * u (m + 1) + E (m + 3) := by
  unfold u
  rw [A_rec]
  have h1 := goldenRatio_add_goldenConj
  have h2 := goldenRatio_mul_goldenConj
  have h5 : √5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  linear_combination (A (m + 2)) * h1 - A (m + 1) * h2 - (A (m + 1) / 2) * h5

lemma z_rec (m : ℕ) : z (m + 2) = ψ * z (m + 1) + E (m + 3) := by
  unfold z
  rw [A_rec]
  have h1 := goldenRatio_add_goldenConj
  have h2 := goldenRatio_mul_goldenConj
  have h5 : √5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  linear_combination (A (m + 2)) * h1 - A (m + 1) * h2 - (A (m + 1) / 2) * h5

noncomputable def V (k : ℕ) : ℝ := u (k + 1) / φ ^ (k + 2)

lemma V_succ (k : ℕ) : V (k + 1) = V k + E (k + 3) / φ ^ (k + 3) := by
  unfold V
  rw [u_rec]
  have hp : φ ≠ 0 := goldenRatio_ne_zero
  field_simp
  ring

lemma V_mono : Monotone V := by
  apply monotone_nat_of_le_succ
  intro k
  rw [V_succ]
  have := E_nonneg (k + 3)
  have : 0 < φ ^ (k + 3) := pow_pos goldenRatio_pos _
  have : 0 ≤ E (k + 3) / φ ^ (k + 3) := by positivity
  linarith

lemma V_tail (N j : ℕ) : V (N + j) ≤ V N + 4 * r ^ (N + 3) * (1 - r ^ j) / (1 - r) := by
  have hr : r < 1 := by linarith [r_le]
  have hr1 : 0 < 1 - r := by linarith
  induction j with
  | zero => simp
  | succ j ih =>
    rw [← add_assoc, V_succ]
    have h := E_div_le (N + j + 3)
    have : V N + 4 * r ^ (N + 3) * (1 - r ^ (j + 1)) / (1 - r)
        = V N + 4 * r ^ (N + 3) * (1 - r ^ j) / (1 - r) + 4 * r ^ (N + j + 3) := by
      field_simp
      ring
    rw [this]
    linarith

lemma V_bdd (N k : ℕ) : V k ≤ V N + 4 * r ^ (N + 3) / (1 - r) := by
  have hr : r < 1 := by linarith [r_le]
  have hr1 : 0 < 1 - r := by linarith
  have hpos : 0 ≤ 4 * r ^ (N + 3) / (1 - r) := by
    have := r_nonneg; positivity
  rcases le_or_gt k N with h | h
  · have := V_mono h; linarith
  · obtain ⟨j, rfl⟩ : ∃ j, k = N + j := ⟨k - N, by omega⟩
    have h1 := V_tail N j
    have h2 : 4 * r ^ (N + 3) * (1 - r ^ j) / (1 - r) ≤ 4 * r ^ (N + 3) / (1 - r) := by
      apply div_le_div_of_nonneg_right _ hr1.le
      have : 0 ≤ r ^ j := pow_nonneg r_nonneg j
      have : 0 ≤ 4 * r ^ (N + 3) := by have := r_nonneg; positivity
      nlinarith
    linarith

lemma z_bound (k : ℕ) : |z (k + 1)| ≤ 30 * √2 ^ k := by
  induction k with
  | zero =>
    simp only [pow_zero, mul_one]
    unfold z A
    have h1 : a 2 = 1 := by decide
    have h2 : a 1 = 1 := by decide
    rw [h1, h2]
    have := phi_bounds
    rw [abs_le]; constructor <;> push_cast <;> linarith [this.1, this.2]
  | succ k ih =>
    rw [z_rec]
    have hpsi : |ψ| ≤ 1 := by
      rw [abs_le]; constructor <;> linarith [neg_one_lt_goldenConj, goldenConj_neg]
    have hE := E_le (k + 3)
    have hE0 := E_nonneg (k + 3)
    have hs := sqrt2_bounds
    have hs2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hsk : 0 ≤ √2 ^ k := by positivity
    have h1 : |ψ * z (k + 1) + E (k + 3)| ≤ |z (k + 1)| + E (k + 3) := by
      calc |ψ * z (k + 1) + E (k + 3)| ≤ |ψ * z (k + 1)| + |E (k + 3)| := abs_add_le _ _
        _ = |ψ| * |z (k + 1)| + E (k + 3) := by rw [abs_mul, abs_of_nonneg hE0]
        _ ≤ 1 * |z (k + 1)| + E (k + 3) := by
            gcongr
        _ = |z (k + 1)| + E (k + 3) := by ring
    have h3 : √2 ^ (k + 3) = 2 * √2 * √2 ^ k := by
      rw [pow_add, show (3 : ℕ) = 2 + 1 by rfl, pow_add, hs2]; ring
    rw [h3] at hE
    have h4 : 30 * √2 ^ (k + 1) = 30 * √2 * √2 ^ k := by rw [pow_succ]; ring
    rw [h4]
    nlinarith

lemma y_tendsto : Tendsto (fun k : ℕ => z (k + 1) / φ ^ (k + 2)) atTop (𝓝 0) := by
  have hr : r < 1 := by linarith [r_le]
  have hlim : Tendsto (fun k : ℕ => 30 * r ^ k) atTop (𝓝 0) := by
    have := tendsto_pow_atTop_nhds_zero_of_lt_one r_nonneg hr
    simpa using this.const_mul 30
  apply squeeze_zero_norm _ hlim
  intro k
  rw [Real.norm_eq_abs, abs_div, abs_of_pos (pow_pos goldenRatio_pos _)]
  have hb := z_bound k
  have hp : φ ^ k ≤ φ ^ (k + 2) := pow_le_pow_right₀ one_lt_goldenRatio.le (by omega)
  have hpk : 0 < φ ^ k := pow_pos goldenRatio_pos k
  rw [div_le_iff₀ (pow_pos goldenRatio_pos _)]
  have : r ^ k * φ ^ k = √2 ^ k := by
    rw [r, div_pow, div_mul_cancel₀ _ (pow_ne_zero k goldenRatio_ne_zero)]
  have h0 : 0 ≤ r ^ k := pow_nonneg r_nonneg k
  nlinarith


lemma a280 : a 280 = 60190355574386287857630036102383011175431993826927898307473 := by decide +kernel
lemma a279 : a 279 = 37199685539912425694001579773463876944484599838726235977600 := by decide +kernel
lemma f280 : Nat.fib 280 = 14691098406862188148944207245954912110548093601382197697835 := by decide +kernel
lemma f279 : Nat.fib 279 = 9079598147510263717870894449029933369491131786514446266146 := by decide +kernel

lemma phi_pow : φ ^ 280 = φ * 14691098406862188148944207245954912110548093601382197697835 + 9079598147510263717870894449029933369491131786514446266146 := by
  have h := goldenRatio_mul_fib_succ_add_fib 279
  rw [f280, f279] at h
  push_cast at h
  linarith

lemma sqrt5_eq : √5 = 2 * φ - 1 := by unfold goldenRatio; ring

lemma psi_eq : ψ = 1 - φ := by linarith [goldenRatio_add_goldenConj]

lemma num_low : (1.83226227102725 : ℝ) * √5 * φ ^ 280 ≤ φ * (A 280 - ψ * A 279) := by
  unfold A
  rw [a280, a279, phi_pow, sqrt5_eq, psi_eq]
  push_cast
  nlinarith [goldenRatio_sq, goldenRatio_pos]

lemma num_up : φ * (A 280 - ψ * A 279 + (3 / 10 ^ 15) * φ ^ 280)
    < (1.83226227102726 : ℝ) * √5 * φ ^ 280 := by
  unfold A
  rw [a280, a279, phi_pow, sqrt5_eq, psi_eq]
  push_cast
  nlinarith [goldenRatio_sq, goldenRatio_pos]

end OMA.P293636

open OMA.S_oeis_a293636 OMA.P293636 Real Filter Topology in
open scoped goldenRatio in
theorem OMA.solution : type_of% @OMA.S_oeis_a293636.main := by
  have hr : r < 1 := by linarith [r_le]
  have hr1 : 0 < 1 - r := by linarith
  set B := V 278 + 4 * r ^ (278 + 3) / (1 - r) with hB
  have hbdd : BddAbove (Set.range V) := by
    refine ⟨B, ?_⟩
    rintro y ⟨k, rfl⟩
    exact V_bdd 278 k
  set L := ⨆ k, V k with hLdef
  have hL : Tendsto V atTop (𝓝 L) := tendsto_atTop_ciSup V_mono hbdd
  have hL1 : V 278 ≤ L := le_ciSup hbdd 278
  have hL2 : L ≤ B := ciSup_le (fun k => V_bdd 278 k)
  have hs5 : 0 < √5 := by rw [sqrt5_eq]; linarith [one_lt_goldenRatio]
  have hφ0 : 0 < φ := goldenRatio_pos
  have hp280 : 0 < φ ^ 280 := pow_pos hφ0 280
  have hV : V 278 = (A 280 - ψ * A 279) / φ ^ 280 := by
    unfold V u; norm_num
  have htail : 4 * r ^ (278 + 3) / (1 - r) ≤ (3 / 10 ^ 15) := by
    have h1 : r ^ 281 ≤ (7 / 8 : ℝ) ^ 281 := pow_le_pow_left₀ r_nonneg r_le 281
    have h2 : (7 / 8 : ℝ) ^ 281 ≤ (7 / 8) ^ 280 :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by norm_num)
    have h3 : (7 / 8 : ℝ) ^ 280 = ((7 / 8) ^ 20) ^ 14 := by rw [← pow_mul]
    have h4 : (7 / 8 : ℝ) ^ 20 ≤ 693 / 10000 := by norm_num
    have h5 : ((7 / 8 : ℝ) ^ 20) ^ 14 ≤ (693 / 10000) ^ 14 :=
      pow_le_pow_left₀ (by positivity) h4 14
    have k1 : r ^ 281 ≤ (693 / 10000 : ℝ) ^ 14 := le_trans h1 (le_trans h2 (h3 ▸ h5))
    have k2 : (693 / 10000 : ℝ) ^ 14 ≤ 3 / (32 * 10 ^ 15) := by norm_num
    rw [div_le_iff₀ hr1]
    show 4 * r ^ 281 ≤ 3 / 10 ^ 15 * (1 - r)
    have := r_le
    linarith
  have h2V : V 278 * φ ^ 280 = A 280 - ψ * A 279 := by
    rw [hV]; field_simp
  set c := φ * L / √5 with hc
  have hlow : (1.83226227102725 : ℝ) ≤ c := by
    rw [hc, le_div_iff₀ hs5]
    have h3 : φ * V 278 ≤ φ * L := mul_le_mul_of_nonneg_left hL1 hφ0.le
    have h4 : ((1.83226227102725 : ℝ) * √5) * φ ^ 280 ≤ (φ * V 278) * φ ^ 280 := by
      rw [mul_assoc φ, h2V]; exact num_low
    exact (le_of_mul_le_mul_right h4 hp280).trans h3
  have hup : c < 1.83226227102726 := by
    rw [hc, div_lt_iff₀ hs5]
    have h2 : φ * L ≤ φ * (V 278 + (3 / 10 ^ 15)) :=
      mul_le_mul_of_nonneg_left (by linarith) hφ0.le
    have h3 : φ * (V 278 + (3 / 10 ^ 15)) * φ ^ 280
        = φ * (A 280 - ψ * A 279 + (3 / 10 ^ 15) * φ ^ 280) := by
      rw [← h2V]; ring
    have h4 : φ * (V 278 + (3 / 10 ^ 15)) * φ ^ 280 < ((1.83226227102726 : ℝ) * √5) * φ ^ 280 := by
      rw [h3]; exact num_up
    exact lt_of_le_of_lt h2 (lt_of_mul_lt_mul_right h4 hp280.le)
  have hcpos : 0 < c := by linarith
  have hid : ∀ k : ℕ, A (k + 2) / φ ^ (k + 2)
      = (φ * V k - ψ * (z (k + 1) / φ ^ (k + 2))) / √5 := by
    intro k
    have key : φ * u (k + 1) - ψ * z (k + 1) = √5 * A (k + 2) := by
      unfold u z
      rw [← goldenRatio_sub_goldenConj]
      ring
    rw [show φ * V k - ψ * (z (k + 1) / φ ^ (k + 2))
        = (φ * u (k + 1) - ψ * z (k + 1)) / φ ^ (k + 2) by unfold V; ring, key]
    field_simp
  have hlim2 : Tendsto (fun k : ℕ => A (k + 2) / φ ^ (k + 2)) atTop (𝓝 c) := by
    have := ((hL.const_mul φ).sub (y_tendsto.const_mul ψ)).div_const √5
    simp only [mul_zero, sub_zero] at this
    refine this.congr ?_
    intro k
    rw [hid k]
  have hlim : Tendsto (fun n : ℕ => A n / φ ^ n) atTop (𝓝 c) :=
    (tendsto_add_atTop_iff_nat (f := fun n : ℕ => A n / φ ^ n) 2).mp hlim2
  refine ⟨c, hlow, hup, ?_⟩
  have hφdef : (1 + Real.sqrt 5) / 2 = φ := rfl
  simp only [hφdef]
  apply Asymptotics.isEquivalent_of_tendsto_one
  have := hlim.div_const c
  rw [div_self hcpos.ne'] at this
  refine this.congr ?_
  intro n
  simp only [Pi.div_apply, A]
  field_simp

-- The statement statements/oeis-a293636.lean is now merged upstream; this proof was re-checked against it (tools/check.sh: accepted).
