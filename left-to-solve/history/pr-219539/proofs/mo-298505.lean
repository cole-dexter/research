import OMAStatements.S_mo_298505

/-! Proof for mo-298505. Cycle lengths L(m) = 100^((m+1)^2). Borel-Cantelli I shows that a.s. for all
large m some cycle among the first 4^(m+1) has level at least m; the first such cycle lasts at least
three times the elapsed time, so the sample time average at its end is at most 1/4 or at least 3/4.
The marginal at each time is a fair bit (Fubini and independence of the labels from the levels). -/

namespace OMA.P298505
open OMA.S_mo_298505 MeasureTheory Set Filter
open scoped Topology BoundedContinuousFunction

/-- The cycle length function. -/
def LL (m : ℕ) : ℕ := 100 ^ ((m + 1) ^ 2)

lemma LL_pos (m : ℕ) : 0 < LL m := by unfold LL; positivity

lemma LL_mono : StrictMono LL := by
  intro a b h
  unfold LL
  apply Nat.pow_lt_pow_right (by norm_num)
  exact Nat.pow_lt_pow_left (by omega) (by norm_num)

lemma start_succ (u : Levels) (j : ℕ) : start LL u (j + 1) = start LL u j + LL (u j) := by
  simp [start, Finset.sum_range_succ]

lemma start_mono (u : Levels) {a b : ℕ} (h : a ≤ b) : start LL u a ≤ start LL u b := by
  unfold start
  exact Finset.sum_le_sum_of_subset (Finset.range_subset_range.2 h)

lemma le_start (u : Levels) (j : ℕ) : j ≤ start LL u j := by
  induction j with
  | zero => simp [start]
  | succ j ih => rw [start_succ]; have := LL_pos (u j); omega

lemma start_lt_succ (u : Levels) (j : ℕ) : start LL u j < start LL u (j + 1) := by
  rw [start_succ]; have := LL_pos (u j); omega

lemma slot_eq (u : Levels) (j k : ℕ) (h1 : start LL u j ≤ k) (h2 : k < start LL u (j + 1)) :
    slot LL u k = j := by
  unfold slot
  rw [Nat.findGreatest_eq_iff]
  refine ⟨le_trans (le_start u j) h1, fun _ => h1, fun n hn _ hle => ?_⟩
  have := start_mono u (show j + 1 ≤ n by omega)
  omega

lemma path_eq (ω : Sample) (j : ℕ) (s : ℝ) (h1 : (start LL ω.1 j : ℝ) ≤ s)
    (h2 : s < (start LL ω.1 (j + 1) : ℝ)) :
    path LL ω s = if ω.2 j then 1 else 0 := by
  have hs : 0 ≤ s := le_trans (Nat.cast_nonneg _) h1
  have k1 : start LL ω.1 j ≤ ⌊s⌋₊ := Nat.le_floor h1
  have k2 : ⌊s⌋₊ < start LL ω.1 (j + 1) := (Nat.floor_lt hs).2 h2
  unfold path
  rw [slot_eq ω.1 j _ k1 k2]

lemma path_measurable (ω : Sample) : Measurable (path LL ω) := by
  unfold path
  exact (measurable_from_nat (f := fun k : ℕ => if ω.2 (slot LL ω.1 k) then (1:ℝ) else 0)).comp
    Nat.measurable_floor

lemma path_nonneg (ω : Sample) (s : ℝ) : 0 ≤ path LL ω s := by
  unfold path; split_ifs <;> norm_num

lemma path_le_one (ω : Sample) (s : ℝ) : path LL ω s ≤ 1 := by
  unfold path; split_ifs <;> norm_num

lemma path_io (ω : Sample) (a b : ℝ) : IntegrableOn (path LL ω) (Ioc a b) volume := by
  apply Measure.integrableOn_of_bounded (M := 1)
  · exact measure_Ioc_lt_top.ne
  · exact (path_measurable ω).aestronglyMeasurable
  · exact Filter.Eventually.of_forall fun s => by
      rw [Real.norm_eq_abs, abs_le]; exact ⟨by linarith [path_nonneg ω s], path_le_one ω s⟩

lemma path_ii (ω : Sample) (a b : ℝ) : IntervalIntegrable (path LL ω) volume a b :=
  ⟨path_io ω a b, path_io ω b a⟩

lemma int_cycle (ω : Sample) (j : ℕ) :
    ∫ s in (start LL ω.1 j : ℝ)..(start LL ω.1 (j + 1) : ℝ), path LL ω s =
      (if ω.2 j then (1:ℝ) else 0) * ((start LL ω.1 (j + 1) : ℝ) - start LL ω.1 j) := by
  have hle : (start LL ω.1 j : ℝ) ≤ start LL ω.1 (j + 1) := by
    exact_mod_cast (start_lt_succ ω.1 j).le
  rw [intervalIntegral.integral_of_le hle, integral_Ioc_eq_integral_Ioo,
    setIntegral_congr_fun measurableSet_Ioo (g := fun _ => (if ω.2 j then (1:ℝ) else 0))
      (fun s hs => path_eq ω j s hs.1.le hs.2), setIntegral_const, Real.volume_real_Ioo_of_le hle,
    smul_eq_mul, mul_comm]

lemma pow_bound (m : ℕ) : 3 * 4 ^ (m + 1) * 100 ^ (m ^ 2) ≤ 100 ^ ((m + 1) ^ 2) := by
  have e : (m + 1) ^ 2 = m ^ 2 + (2 * m + 1) := by ring
  have h1 : 4 ^ (m + 1) ≤ 4 ^ (2 * m + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h2 : 3 * 4 ^ (2 * m + 1) ≤ 100 ^ (2 * m + 1) := by
    have : (100:ℕ) ^ (2 * m + 1) = 25 ^ (2 * m + 1) * 4 ^ (2 * m + 1) := by
      rw [← mul_pow]; norm_num
    rw [this]
    apply Nat.mul_le_mul_right
    calc 3 ≤ 25 := by norm_num
      _ = 25 ^ 1 := by norm_num
      _ ≤ 25 ^ (2 * m + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  calc 3 * 4 ^ (m + 1) * 100 ^ (m ^ 2) = 100 ^ (m ^ 2) * (3 * 4 ^ (m + 1)) := by ring
    _ ≤ 100 ^ (m ^ 2) * 100 ^ (2 * m + 1) := Nat.mul_le_mul_left _ (by omega)
    _ = 100 ^ ((m + 1) ^ 2) := by rw [← pow_add, e]

lemma key (ω : Sample) (m : ℕ) (h : ∃ i < 4 ^ (m + 1), m ≤ ω.1 i) :
    ∃ t : ℝ, (LL m : ℝ) ≤ t ∧ 1 / 4 ≤ |avg (path LL ω) t - 1 / 2| := by
  classical
  set u := ω.1 with hu
  let j := Nat.find h
  have hj : j < 4 ^ (m + 1) ∧ m ≤ u j := Nat.find_spec h
  have hmin : ∀ i < j, u i < m := by
    intro i hi
    by_contra hc
    exact Nat.find_min h hi ⟨lt_trans hi hj.1, by omega⟩
  have hS : start LL u j ≤ j * 100 ^ (m ^ 2) := by
    unfold start
    have := Finset.sum_le_card_nsmul (Finset.range j) (fun i => LL (u i)) (100 ^ (m ^ 2))
      (fun i hi => by
        have := hmin i (Finset.mem_range.1 hi)
        unfold LL
        apply Nat.pow_le_pow_right (by norm_num)
        exact Nat.pow_le_pow_left (by omega) 2)
    simpa using this
  have hD : LL m ≤ LL (u j) := LL_mono.monotone hj.2
  have hSD : 3 * start LL u j ≤ LL (u j) := by
    have := pow_bound m
    have h4 : j * 100 ^ (m ^ 2) ≤ 4 ^ (m + 1) * 100 ^ (m ^ 2) :=
      Nat.mul_le_mul_right _ hj.1.le
    have hLm : LL m = 100 ^ ((m + 1) ^ 2) := rfl
    calc 3 * start LL u j ≤ 3 * (j * 100 ^ (m ^ 2)) := Nat.mul_le_mul_left _ hS
      _ ≤ 3 * (4 ^ (m + 1) * 100 ^ (m ^ 2)) := Nat.mul_le_mul_left _ h4
      _ = 3 * 4 ^ (m + 1) * 100 ^ (m ^ 2) := by ring
      _ ≤ LL m := by rw [hLm]; exact this
      _ ≤ LL (u j) := hD
  have hsucc := start_succ u j
  refine ⟨(start LL u (j + 1) : ℝ), ?_, ?_⟩
  · rw [hsucc]; push_cast; have : (LL m : ℝ) ≤ LL (u j) := by exact_mod_cast hD
    have : (0:ℝ) ≤ start LL u j := Nat.cast_nonneg _
    linarith
  · set s : ℝ := (start LL u j : ℝ) with hs
    set d : ℝ := (LL (u j) : ℝ) with hd
    have hs0 : 0 ≤ s := Nat.cast_nonneg _
    have hd0 : 0 < d := by rw [hd]; exact_mod_cast LL_pos _
    have h3 : 3 * s ≤ d := by rw [hs, hd]; exact_mod_cast hSD
    have hT : (start LL u (j + 1) : ℝ) = s + d := by rw [hsucc]; push_cast; rfl
    have hsplit := intervalIntegral.integral_add_adjacent_intervals (path_ii ω 0 s)
      (path_ii ω s (start LL u (j + 1)))
    have hcyc := int_cycle ω j
    rw [← hu] at hcyc
    rw [← hs, hT] at hcyc
    have hI0 : 0 ≤ ∫ x in (0:ℝ)..s, path LL ω x :=
      intervalIntegral.integral_nonneg hs0 (fun x _ => path_nonneg ω x)
    have hI1 : (∫ x in (0:ℝ)..s, path LL ω x) ≤ s := by
      have := intervalIntegral.integral_mono_on hs0 (path_ii ω 0 s) intervalIntegrable_const
        (fun x _ => path_le_one ω x)
      simpa using this
    unfold avg
    rw [hT] at hsplit
    rw [hT, ← hsplit, hcyc]
    have hpos : 0 < s + d := by linarith
    split_ifs with hc
    · have : 3 / 4 ≤ ((∫ x in (0:ℝ)..s, path LL ω x) + 1 * (s + d - s)) / (s + d) := by
        rw [le_div_iff₀ hpos]; nlinarith
      rw [le_abs]; left; linarith
    · have : ((∫ x in (0:ℝ)..s, path LL ω x) + 0 * (s + d - s)) / (s + d) ≤ 1 / 4 := by
        rw [div_le_iff₀ hpos]; nlinarith
      rw [le_abs]; right; linarith

lemma half_ne : half ≠ 0 := by
  intro h
  have := congrArg Subtype.val h
  simp [half] at this

lemma lawLevel_singleton (m : ℕ) : lawLevel {m} = ENNReal.ofReal ((1 / 2 : ℝ) ^ (m + 1)) := by
  unfold lawLevel
  rw [ProbabilityTheory.geometricMeasure_singleton half_ne]
  congr 1
  have : ((half : unitInterval) : ℝ) = 1 / 2 := rfl
  rw [this, pow_succ]; norm_num

lemma real_bound (m : ℕ) :
    (1 - (1 / 2 : ℝ) ^ (m + 1)) ^ (4 ^ (m + 1)) ≤ (1 / 2 : ℝ) ^ m := by
  set x : ℝ := (1 / 2 : ℝ) ^ (m + 1) with hx
  have hx0 : 0 ≤ x := by positivity
  have hx1 : x ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have h1 : (1 - x) ^ (4 ^ (m + 1)) ≤ Real.exp (-x) ^ (4 ^ (m + 1)) :=
    pow_le_pow_left₀ (by linarith) (Real.one_sub_le_exp_neg x) _
  have h2 : Real.exp (-x) ^ (4 ^ (m + 1)) = Real.exp (-(2 : ℝ) ^ (m + 1)) := by
    rw [← Real.exp_nat_mul]
    congr 1
    rw [hx]; push_cast
    rw [show (4:ℝ) ^ (m + 1) = 2 ^ (m + 1) * 2 ^ (m + 1) by rw [← mul_pow]; norm_num]
    rw [show ((1:ℝ) / 2) ^ (m + 1) = 1 / 2 ^ (m + 1) by rw [div_pow, one_pow]]
    field_simp
  have h3 : (m : ℝ) ≤ (2 : ℝ) ^ (m + 1) := by
    have : m < 2 ^ (m + 1) := lt_trans (Nat.lt_two_pow_self) (Nat.pow_lt_pow_right (by norm_num) (by omega))
    exact_mod_cast this.le
  have h4 : Real.exp (-(2 : ℝ) ^ (m + 1)) ≤ Real.exp (-1) ^ m := by
    rw [← Real.exp_nat_mul]; apply Real.exp_le_exp.2; nlinarith
  have h5 : Real.exp (-1) ≤ 1 / 2 := by
    have := Real.add_one_le_exp (1 : ℝ)
    rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos 1) (by norm_num)]
    norm_num; linarith
  have h6 : Real.exp (-1) ^ m ≤ (1 / 2 : ℝ) ^ m := pow_le_pow_left₀ (Real.exp_pos _).le h5 _
  linarith

lemma levels_bad (m : ℕ) :
    levels {u : Levels | ∀ i < 4 ^ (m + 1), u i < m} ≤ (2⁻¹ : ENNReal) ^ m := by
  have hset : {u : Levels | ∀ i < 4 ^ (m + 1), u i < m} =
      Set.pi ↑(Finset.range (4 ^ (m + 1))) (fun _ => Set.Iio m) := by
    ext u; simp
  rw [hset, levels]
  erw [Measure.infinitePi_pi (μ := fun _ : ℕ => lawLevel) (fun _ _ => measurableSet_Iio)]
  rw [Finset.prod_const, Finset.card_range]
  have hI : lawLevel (Set.Iio m) ≤ ENNReal.ofReal (1 - (1 / 2 : ℝ) ^ (m + 1)) := by
    have hsub : Set.Iio m ⊆ ({m} : Set ℕ)ᶜ := by intro x hx; simp at hx ⊢; omega
    calc lawLevel (Set.Iio m) ≤ lawLevel ({m} : Set ℕ)ᶜ := measure_mono hsub
      _ = 1 - lawLevel {m} := prob_compl_eq_one_sub (measurableSet_singleton m)
      _ = ENNReal.ofReal (1 - (1 / 2 : ℝ) ^ (m + 1)) := by
        rw [lawLevel_singleton, ENNReal.ofReal_sub _ (by positivity), ENNReal.ofReal_one]
  calc lawLevel (Set.Iio m) ^ (4 ^ (m + 1))
      ≤ ENNReal.ofReal (1 - (1 / 2 : ℝ) ^ (m + 1)) ^ (4 ^ (m + 1)) := pow_le_pow_left' hI _
    _ = ENNReal.ofReal ((1 - (1 / 2 : ℝ) ^ (m + 1)) ^ (4 ^ (m + 1))) := by
        rw [ENNReal.ofReal_pow]
        have : (1 / 2 : ℝ) ^ (m + 1) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
        linarith
    _ ≤ ENNReal.ofReal ((1 / 2 : ℝ) ^ m) := ENNReal.ofReal_le_ofReal (real_bound m)
    _ = (2⁻¹ : ENNReal) ^ m := by
        rw [ENNReal.ofReal_pow (by norm_num)]; congr 1; rw [one_div, ENNReal.ofReal_inv_of_pos (by norm_num)]; simp

lemma ae_eventually_good : ∀ᵐ u ∂levels, ∀ᶠ m in atTop, ∃ i < 4 ^ (m + 1), m ≤ u i := by
  have hs : (∑' m, levels {u : Levels | ∀ i < 4 ^ (m + 1), u i < m}) ≠ ⊤ := by
    apply ne_top_of_le_ne_top (b := ∑' m : ℕ, (2⁻¹ : ENNReal) ^ m)
    · rw [ENNReal.tsum_geometric_two]; exact ENNReal.ofNat_ne_top
    · exact ENNReal.tsum_le_tsum levels_bad
  filter_upwards [ae_eventually_notMem hs] with u hu
  filter_upwards [hu] with m hm
  simp only [Set.mem_ofPred_eq, not_forall, not_lt] at hm
  obtain ⟨i, hi, h⟩ := hm
  exact ⟨i, hi, h⟩

/-- The clamp test function. -/
noncomputable def clampF : ℝ →ᵇ ℝ :=
  BoundedContinuousFunction.mkOfBound ⟨fun x => max 0 (min x 1), by fun_prop⟩ 1 (by
    intro x y
    simp only [ContinuousMap.coe_mk, Real.dist_eq]
    rw [abs_le]
    constructor <;>
    · rcases le_total x 1 with h | h <;> rcases le_total y 1 with h' | h' <;>
      rcases le_total 0 (min x 1) with g | g <;> rcases le_total 0 (min y 1) with g' | g' <;>
      simp_all <;> linarith)

lemma clampF_apply (x : ℝ) : clampF x = max 0 (min x 1) := rfl

lemma clampF_path (ω : Sample) (t : ℝ) : clampF (path LL ω t) = path LL ω t := by
  rw [clampF_apply]; unfold path; split_ifs <;> norm_num

lemma LL_ge (m : ℕ) : (m : ℝ) ≤ LL m := by
  have h1 : m < 100 ^ m := Nat.lt_pow_self (by norm_num)
  have h2 : 100 ^ m ≤ 100 ^ ((m + 1) ^ 2) := Nat.pow_le_pow_right (by norm_num) (by nlinarith)
  exact_mod_cast (lt_of_lt_of_le h1 h2).le

lemma not_tendsto (ω : Sample) (hω : ∀ᶠ m in atTop, ∃ i < 4 ^ (m + 1), m ≤ ω.1 i) :
    ¬ Tendsto (avg (fun t => clampF (path LL ω t))) atTop (𝓝 ((clampF 0 + clampF 1) / 2)) := by
  have hc : (clampF 0 + clampF 1) / 2 = 1 / 2 := by
    rw [clampF_apply, clampF_apply]; norm_num
  have hf : (fun t => clampF (path LL ω t)) = path LL ω := funext (clampF_path ω)
  rw [hc, hf]
  intro htend
  have hev := htend.eventually (Metric.ball_mem_nhds (1 / 2 : ℝ) (by norm_num : (0:ℝ) < 1 / 4))
  obtain ⟨T0, hT0⟩ := eventually_atTop.1 hev
  obtain ⟨M, hM⟩ := eventually_atTop.1 hω
  set m := max M ⌈T0⌉₊
  obtain ⟨t, ht, hbad⟩ := key ω m (hM m (le_max_left _ _))
  have hm1 : T0 ≤ (m : ℝ) := by
    have := Nat.le_ceil T0
    have h2 : (⌈T0⌉₊ : ℝ) ≤ m := by exact_mod_cast le_max_right M ⌈T0⌉₊
    linarith
  have := hT0 t (by linarith [LL_ge m])
  rw [Real.dist_eq] at this
  linarith

lemma samples_fst : samples.map Prod.fst = levels := by
  rw [samples, Measure.map_fst_prod]; simp

lemma ae_not_tendsto : ∀ᵐ ω ∂samples,
    ¬ Tendsto (avg (fun t => clampF (path LL ω t))) atTop (𝓝 ((clampF 0 + clampF 1) / 2)) := by
  have h : ∀ᵐ u ∂(samples.map Prod.fst), ∀ᶠ m in atTop, ∃ i < 4 ^ (m + 1), m ≤ u i := by
    rw [samples_fst]; exact ae_eventually_good
  filter_upwards [ae_of_ae_map measurable_fst.aemeasurable h] with ω hω
  exact not_tendsto ω hω

lemma measurable_start (k : ℕ) : Measurable (fun u : Levels => start LL u k) := by
  unfold start
  exact Finset.measurable_sum _ (fun i _ => (measurable_from_nat (f := LL)).comp (measurable_pi_apply i))

lemma measurable_slot (n : ℕ) : Measurable (fun u : Levels => slot LL u n) := by
  unfold slot
  exact measurable_findGreatest (fun k _ => measurable_start k measurableSet_Iic)

lemma measurable_sel (n : ℕ) : Measurable (fun ω : Sample => ω.2 (slot LL ω.1 n)) := by
  have h1 : Measurable (fun p : ℕ × Labels => p.2 p.1) :=
    measurable_from_prod_countable_right (fun x => measurable_pi_apply x)
  exact h1.comp (((measurable_slot n).comp measurable_fst).prodMk measurable_snd)

lemma integral_lawLabel (g : Bool → ℝ) : ∫ x, g x ∂lawLabel = (g false + g true) / 2 := by
  unfold lawLabel
  rw [ProbabilityTheory.bernoulliMeasure_def, integral_add_measure (Integrable.of_finite) (Integrable.of_finite),
    integral_smul_nnreal_measure, integral_smul_nnreal_measure, integral_dirac, integral_dirac]
  have h1 : ((unitInterval.toNNReal half : NNReal) : ℝ) = 1 / 2 := rfl
  have h2 : ((unitInterval.toNNReal (unitInterval.symm half) : NNReal) : ℝ) = 1 / 2 := by
    show (1 : ℝ) - 1 / 2 = 1 / 2
    norm_num
  rw [NNReal.smul_def, NNReal.smul_def, smul_eq_mul, smul_eq_mul, h1, h2]
  ring

lemma marg (f : ℝ →ᵇ ℝ) (t : ℝ) : ∫ ω, f (path LL ω t) ∂samples = (f 0 + f 1) / 2 := by
  haveI : IsProbabilityMeasure samples := by unfold samples; infer_instance
  set n := ⌊t⌋₊
  set g : Bool → ℝ := fun b => f (if b then 1 else 0) with hg
  have hF : (fun ω => f (path LL ω t)) = fun ω : Sample => g (ω.2 (slot LL ω.1 n)) := by
    funext ω; unfold path; simp only [hg]; split_ifs <;> rfl
  rw [hF]
  have hgm : Measurable g := measurable_of_finite g
  have hint : Integrable (fun ω : Sample => g (ω.2 (slot LL ω.1 n))) samples := by
    refine Integrable.of_bound (hgm.comp (measurable_sel n)).aestronglyMeasurable ‖f‖ ?_
    exact Filter.Eventually.of_forall fun ω => f.norm_coe_le_norm _
  rw [samples, integral_prod _ hint]
  have hinner : ∀ u : Levels, ∫ b, g (b (slot LL u n)) ∂labels = (f 0 + f 1) / 2 := by
    intro u
    have hmap : labels.map (fun b : Labels => b (slot LL u n)) = lawLabel := by
      unfold labels
      exact Measure.infinitePi_map_eval _ _
    rw [← integral_map (measurable_pi_apply _).aemeasurable hgm.aestronglyMeasurable, hmap,
      integral_lawLabel]
    simp [hg]
  simp only [hinner]
  simp

lemma avg_tendsto (f : ℝ →ᵇ ℝ) :
    Tendsto (avg (fun s => ∫ ω, f (path LL ω s) ∂samples)) atTop (𝓝 ((f 0 + f 1) / 2)) := by
  have h : (fun s => ∫ ω, f (path LL ω s) ∂samples) = fun _ => (f 0 + f 1) / 2 := funext (marg f)
  rw [h]
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  unfold avg
  rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero]
  field_simp

end OMA.P298505

theorem OMA.solution : type_of% @OMA.S_mo_298505.main :=
  ⟨OMA.P298505.LL, OMA.P298505.LL_mono, OMA.P298505.LL_pos,
    fun f => ⟨OMA.P298505.marg f, OMA.P298505.avg_tendsto f⟩,
    OMA.P298505.clampF, by simp [OMA.P298505.clampF_apply], by simp [OMA.P298505.clampF_apply],
    OMA.P298505.ae_not_tendsto⟩
