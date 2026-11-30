import OMAStatements.S_oeis_a335571


namespace OMA.A335571Aux
open OMA.S_oeis_a335571 Filter Asymptotics

def h0 : Finset ℕ := {0, 30, 32, 36}

lemma h0_card : h0.card = 4 := by decide

lemma h0_adm : Admissible h0 := by
  intro p hp
  by_cases h38 : p ≤ 38
  · have key : ∀ q < 39, q ≠ 1 → ∃ r, r < 3 ∧ ∀ d ∈ h0, ¬ q ∣ r + d := by decide
    obtain ⟨r, -, hr⟩ := key p (by omega) hp.one_lt.ne'
    exact ⟨r, hr⟩
  · refine ⟨1, fun d hd => ?_⟩
    simp only [h0, Finset.mem_insert, Finset.mem_singleton] at hd
    apply Nat.not_dvd_of_pos_of_lt (by omega)
    rcases hd with rfl | rfl | rfl | rfl <;> omega

lemma nu_big (p : ℕ) (hp : 36 < p) : nu p h0 = 4 := by
  unfold nu
  have : h0.image (· % p) = h0 := by
    rw [← Finset.image_id (s := h0)]
    rw [Finset.image_image]
    apply Finset.image_congr
    intro x hx
    simp only [h0, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hx
    simp only [Function.comp, id]
    apply Nat.mod_eq_of_lt
    rcases hx with rfl | rfl | rfl | rfl <;> omega
  rw [this, h0_card]

lemma nu_lt (p : ℕ) (hp : p.Prime) : nu p h0 < p := by
  have h1 : nu p h0 ≤ 4 := by
    unfold nu; rw [← h0_card]; exact Finset.card_image_le
  by_cases h5 : 5 ≤ p
  · omega
  · have : p = 2 ∨ p = 3 := by
      have := hp.two_le
      interval_cases p <;> simp_all <;> norm_num at hp
    rcases this with rfl | rfl <;> decide

lemma real_bound (q : ℝ) (hq : 37 ≤ q) :
    |(1 - 4 / q) / (1 - 1 / q) ^ 4 - 1| ≤ 96 / q ^ 2 := by
  have hq0 : 0 < q := by linarith
  have hq1 : 0 < q - 1 := by linarith
  have e : (1 - 4 / q) / (1 - 1 / q) ^ 4 - 1 = -((6 * q ^ 2 - 4 * q + 1) / (q - 1) ^ 4) := by
    field_simp
    ring
  rw [e, abs_neg, abs_of_nonneg (div_nonneg (by nlinarith) (pow_pos hq1 4).le)]
  rw [div_le_div_iff₀ (pow_pos hq1 4) (by positivity)]
  have h2 : q ^ 4 ≤ 16 * (q - 1) ^ 4 := by
    have : q ≤ 2 * (q - 1) := by linarith
    have := pow_le_pow_left₀ hq0.le this 4
    nlinarith
  nlinarith [sq_nonneg q, sq_nonneg (q - 1)]

noncomputable def fac (p : Nat.Primes) : ℝ :=
  (1 - (nu (p : ℕ) h0 : ℝ) / ((p : ℕ) : ℝ)) / (1 - 1 / ((p : ℕ) : ℝ)) ^ 4

lemma fac_pos (p : Nat.Primes) : 0 < fac p := by
  unfold fac
  have hp2 : (2 : ℝ) ≤ ((p : ℕ) : ℝ) := by exact_mod_cast p.2.two_le
  have hlt : (nu (p : ℕ) h0 : ℝ) < ((p : ℕ) : ℝ) := by exact_mod_cast nu_lt p p.2
  apply div_pos
  · rw [sub_pos, div_lt_one (by linarith)]; exact hlt
  · apply pow_pos; rw [sub_pos, div_lt_one (by linarith)]; linarith

lemma summable_g : Summable (fun p : Nat.Primes => fac p - 1) := by
  have hs : Summable (fun p : Nat.Primes => 96 * (1 / (((p : ℕ) : ℝ)) ^ 2)) := by
    apply Summable.mul_left
    have := (Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < 2)).comp_injective
      (Subtype.val_injective (p := Nat.Prime))
    exact this
  apply Summable.of_norm_bounded_eventually hs
  have hfin : {p : Nat.Primes | ¬ (36 < (p : ℕ))}.Finite := by
    have e : {p : Nat.Primes | ¬ (36 < (p : ℕ))} = Subtype.val ⁻¹' Set.Iic 36 := by
      ext p; simp only [Set.mem_setOf_eq, not_lt]; exact Iff.rfl
    rw [e]
    exact (Set.finite_Iic 36).preimage Subtype.val_injective.injOn
  apply Filter.eventually_cofinite.mpr
  apply hfin.subset
  intro p hp
  simp only [Set.mem_setOf_eq] at hp ⊢
  intro h36
  apply hp
  unfold fac
  rw [nu_big _ h36]
  have : (37 : ℝ) ≤ ((p : ℕ) : ℝ) := by exact_mod_cast h36
  have := real_bound _ this
  rw [Real.norm_eq_abs]
  push_cast
  calc _ ≤ 96 / (((p : ℕ) : ℝ)) ^ 2 := this
    _ = _ := by ring

lemma sing_pos : 0 < singSeries h0 := by
  unfold singSeries
  rw [h0_card]
  have e : ∀ p : Nat.Primes, (1 - (nu (p : ℕ) h0 : ℝ) / ((p : ℕ) : ℝ)) /
      (1 - 1 / ((p : ℕ) : ℝ)) ^ 4 = 1 + (fac p - 1) := fun p => by unfold fac; ring
  simp_rw [e]
  rw [← Real.rexp_tsum_eq_tprod]
  · exact Real.exp_pos _
  · intro p; have := fac_pos p; linarith
  · exact Real.summable_log_one_add_of_summable summable_g


def D : Finset ℕ := (Finset.Ioo 0 36).filter (fun d => d ≠ 30 ∧ d ≠ 32)

lemma notMem_h0 (d : ℕ) (hd : d ∈ D) : d ∉ h0 := by
  simp only [D, Finset.mem_filter, Finset.mem_Ioo] at hd
  simp only [h0, Finset.mem_insert, Finset.mem_singleton]
  omega

lemma count_bdd_of_not_adm (h : Finset ℕ) (hh : ¬ Admissible h) :
    ∃ C : ℕ, ∀ x, count h x ≤ C := by
  unfold Admissible at hh
  push_neg at hh
  obtain ⟨p, hp, hr⟩ := hh
  refine ⟨p + 1, fun x => ?_⟩
  unfold count
  calc _ ≤ (Finset.range (p + 1)).card := by
        apply Finset.card_le_card
        intro n hn
        simp only [Finset.mem_filter] at hn
        obtain ⟨d, hd, hdv⟩ := hr n
        have := (Nat.prime_dvd_prime_iff_eq hp (hn.2 d hd)).mp hdv
        simp only [Finset.mem_range]
        omega
    _ = p + 1 := Finset.card_range _

lemma eventually_log_pow_le :
    ∀ᶠ x : ℕ in atTop, Real.log (x : ℝ) ^ 5 ≤ (x : ℝ) := by
  have h := (Real.isLittleO_pow_log_id_atTop (n := 5)).bound (by norm_num : (0 : ℝ) < 1)
  have h2 := tendsto_natCast_atTop_atTop.eventually h
  filter_upwards [h2, eventually_ge_atTop 3] with x hx hx3
  have hx' : (3 : ℝ) ≤ x := by exact_mod_cast hx3
  have hlog : 0 ≤ Real.log x := Real.log_nonneg (by linarith)
  simp only [Real.norm_eq_abs, id, one_mul] at hx
  rw [abs_of_nonneg (pow_nonneg hlog 5), abs_of_nonneg (by linarith)] at hx
  exact hx

lemma eventually_log_pos : ∀ᶠ x : ℕ in atTop, 1 < Real.log (x : ℝ) := by
  have := (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
    (eventually_gt_atTop (1 : ℝ))
  exact this

lemma one_isBigO : (fun _ : ℕ => (1 : ℝ)) =O[atTop] (fun x : ℕ => (x : ℝ) / Real.log x ^ 5) := by
  apply IsBigO.of_bound 1
  filter_upwards [eventually_log_pow_le, eventually_log_pos] with x hx hl
  have hp : 0 < Real.log x ^ 5 := by positivity
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_one, one_mul,
    abs_of_nonneg (div_nonneg (by linarith) hp.le)]
  rw [le_div_iff₀ hp]; linarith

lemma count_d_isBigO (H : PrimeTuplesConjecture) (d : ℕ) (hd : d ∈ D) :
    (fun x : ℕ => (count (insert d h0) x : ℝ)) =O[atTop]
      (fun x : ℕ => (x : ℝ) / Real.log x ^ 5) := by
  by_cases ha : Admissible (insert d h0)
  · have hc : (insert d h0).card = 5 := by
      rw [Finset.card_insert_of_notMem (notMem_h0 d hd), h0_card]
    have := (H (insert d h0) (Finset.insert_nonempty _ _) ha).isBigO
    rw [hc] at this
    refine this.trans ?_
    have e : (fun x : ℕ => singSeries (insert d h0) * (x : ℝ) / Real.log x ^ 5) =
        (fun x : ℕ => singSeries (insert d h0) * ((x : ℝ) / Real.log x ^ 5)) := by
      funext x; ring
    rw [e]
    exact (isBigO_refl _ _).const_mul_left _
  · obtain ⟨C, hC⟩ := count_bdd_of_not_adm _ ha
    refine IsBigO.trans ?_ one_isBigO
    apply IsBigO.of_bound C
    filter_upwards with x
    simp only [Real.norm_eq_abs, abs_one, mul_one, Nat.abs_cast]
    exact_mod_cast hC x

def Good (n : ℕ) : Prop :=
  n.Prime ∧ (n + 30).Prime ∧ (n + 32).Prime ∧ (n + 36).Prime ∧ ∀ d ∈ D, ¬ (n + d).Prime

lemma count_le (N x : ℕ) (hN : ∀ n, N ≤ n → ¬ Good n) :
    count h0 x ≤ N + ∑ d ∈ D, count (insert d h0) x := by
  unfold count
  calc _ ≤ (Finset.range N ∪ D.biUnion (fun d => (Finset.range (x + 1)).filter
        (fun n => ∀ e ∈ insert d h0, (n + e).Prime))).card := by
        apply Finset.card_le_card
        intro n hn
        simp only [Finset.mem_filter] at hn
        simp only [Finset.mem_union, Finset.mem_range, Finset.mem_biUnion, Finset.mem_filter]
        by_cases hnN : n < N
        · left; exact hnN
        · right
          have hg := hN n (by omega)
          have h4 : ∀ e ∈ h0, (n + e).Prime := hn.2
          simp only [h0, Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp,
            forall_eq, add_zero] at h4
          unfold Good at hg
          push_neg at hg
          obtain ⟨d, hd, hdp⟩ := hg h4.1 h4.2.1 h4.2.2.1 h4.2.2.2
          refine ⟨d, hd, Finset.mem_range.mp hn.1, ?_⟩
          intro e he
          rw [Finset.mem_insert] at he
          rcases he with rfl | he
          · exact hdp
          · exact hn.2 e he
    _ ≤ (Finset.range N).card + (D.biUnion (fun d => (Finset.range (x + 1)).filter
        (fun n => ∀ e ∈ insert d h0, (n + e).Prime))).card := Finset.card_union_le _ _
    _ ≤ N + ∑ d ∈ D, ((Finset.range (x + 1)).filter
        (fun n => ∀ e ∈ insert d h0, (n + e).Prime)).card := by
        rw [Finset.card_range]
        exact Nat.add_le_add_left Finset.card_biUnion_le _

lemma good_unbounded (H : PrimeTuplesConjecture) : ∀ N, ∃ n, N ≤ n ∧ Good n := by
  intro N
  by_contra hcon
  push_neg at hcon
  have hN : ∀ n, N ≤ n → ¬ Good n := fun n hn hg => (hcon n hn) hg
  have hmain := H h0 (by decide) h0_adm
  rw [h0_card] at hmain
  have hS := sing_pos
  set S := singSeries h0
  have hu : (fun x : ℕ => (count h0 x : ℝ)) =O[atTop]
      (fun x : ℕ => (x : ℝ) / Real.log x ^ 5) := by
    have hsum : (fun x : ℕ => (N : ℝ) + ∑ d ∈ D, (count (insert d h0) x : ℝ)) =O[atTop]
        (fun x : ℕ => (x : ℝ) / Real.log x ^ 5) := by
      apply IsBigO.add
      · exact (isBigO_const_one ℝ (N : ℝ) atTop).trans one_isBigO
      · exact IsBigO.sum fun d hd => count_d_isBigO H d hd
    refine IsBigO.trans ?_ hsum
    apply IsBigO.of_bound 1
    filter_upwards with x
    rw [Real.norm_eq_abs, Real.norm_eq_abs, one_mul, Nat.abs_cast,
      abs_of_nonneg (by positivity)]
    exact_mod_cast count_le N x hN
  have hv := hmain.symm.isBigO.trans hu
  obtain ⟨c, hc⟩ := hv.bound
  have hlogbig := (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
    (eventually_gt_atTop (|c| / S + 1))
  obtain ⟨x, hx1, hx2, hx3⟩ := (hc.and (eventually_log_pos.and hlogbig)).exists
  simp only [Function.comp] at hx3
  set L := Real.log (x : ℝ)
  have hL : 0 < L := by linarith
  have hxpos : (0 : ℝ) < x := by
    by_contra hx0
    push_neg at hx0
    have : (x : ℝ) = 0 := le_antisymm hx0 (Nat.cast_nonneg x)
    simp [L, this] at hL
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity),
    abs_of_nonneg (by positivity)] at hx1
  -- S * x / L^4 ≤ c * (x / L^5)  ->  S * L ≤ c
  have key : S * L ≤ c := by
    have h5 : 0 < L ^ 5 := by positivity
    have e1 : S * (x : ℝ) / L ^ 4 = (S * L) * ((x : ℝ) / L ^ 5) := by
      field_simp
    rw [e1] at hx1
    have hpos : 0 < (x : ℝ) / L ^ 5 := by positivity
    exact le_of_mul_le_mul_right hx1 hpos
  have : |c| / S + 1 < L := hx3
  have : |c| < S * L := by
    have := (div_lt_iff₀ hS).mp (by linarith : |c| / S < L)
    linarith
  linarith [le_abs_self c]


lemma count_eq_one (P : ℕ → Prop) [DecidablePred P] (m : ℕ) (hm : 0 < m) (h0 : P 0)
    (h : ∀ k, 0 < k → k < m → ¬ P k) : Nat.count P m = 1 := by
  induction m with
  | zero => omega
  | succ m ih =>
    rw [Nat.count_succ]
    rcases Nat.eq_zero_or_pos m with rfl | hpos
    · simp [h0]
    · rw [ih hpos (fun k hk hkm => h k hk (by omega)), if_neg (h m hpos (by omega))]

lemma memD (d : ℕ) (h1 : 0 < d) (h2 : d < 36) (h3 : d ≠ 30) (h4 : d ≠ 32) : d ∈ D := by
  simp only [D, Finset.mem_filter, Finset.mem_Ioo]
  omega

lemma good_mem (n : ℕ) (hg : Good n) :
    let k := Nat.count Nat.Prime n + 1
    1 ≤ k ∧ (∃ p : ℕ, prime k + 32 = p ∧ prime (k + 1) + 2 = p ∧ prime (k + 2) = p ∧
          prime (k + 3) = p + 4) ∧
        prime (k + 1) ^ prime (k + 3) % prime (k + 2) = prime k % prime (k + 2) ∧
        prime k = n := by
  obtain ⟨h0p, h30, h32, h36, hD⟩ := hg
  set c := Nat.count Nat.Prime n with hc
  have c30 : Nat.count Nat.Prime (n + 30) = c + 1 := by
    rw [Nat.count_add, count_eq_one _ 30 (by norm_num) (by simpa using h0p)]
    intro j hj hj30
    exact hD j (memD j hj (by omega) (by omega) (by omega))
  have c32 : Nat.count Nat.Prime (n + 32) = c + 2 := by
    rw [show n + 32 = (n + 30) + 2 by ring, Nat.count_add, c30,
      count_eq_one _ 2 (by norm_num) (by simpa using h30)]
    intro j hj hj2
    have := hD (30 + j) (memD _ (by omega) (by omega) (by omega) (by omega))
    rwa [← add_assoc] at this
  have c36 : Nat.count Nat.Prime (n + 36) = c + 3 := by
    rw [show n + 36 = (n + 32) + 4 by ring, Nat.count_add, c32,
      count_eq_one _ 4 (by norm_num) (by simpa using h32)]
    intro j hj hj4
    have := hD (32 + j) (memD _ (by omega) (by omega) (by omega) (by omega))
    rwa [← add_assoc] at this
  have p0 : prime (c + 1) = n := by
    simp only [prime, Nat.add_sub_cancel]; rw [hc]; exact Nat.nth_count h0p
  have p1 : prime (c + 1 + 1) = n + 30 := by
    simp only [prime, Nat.add_sub_cancel]; rw [← c30]; exact Nat.nth_count h30
  have p2 : prime (c + 1 + 2) = n + 32 := by
    simp only [prime, show c + 1 + 2 - 1 = c + 2 by omega]; rw [← c32]; exact Nat.nth_count h32
  have p3 : prime (c + 1 + 3) = n + 36 := by
    simp only [prime, show c + 1 + 3 - 1 = c + 3 by omega]; rw [← c36]; exact Nat.nth_count h36
  refine ⟨by omega, ⟨n + 32, by rw [p0], by rw [p1], p2, by rw [p3]⟩, ?_, p0⟩
  rw [p0, p1, p2, p3]
  have hpp := h32
  have := Fact.mk hpp
  rw [← ZMod.natCast_eq_natCast_iff']
  have hz : ((n + 32 : ℕ) : ZMod (n + 32)) = 0 := ZMod.natCast_self _
  have ha : ((n : ℕ) : ZMod (n + 32)) = -32 := by
    have : ((n : ℕ) : ZMod (n + 32)) + 32 = 0 := by exact_mod_cast hz
    linear_combination this
  have hb : ((n + 30 : ℕ) : ZMod (n + 32)) = -2 := by
    push_cast; rw [ha]; ring
  push_cast at hb ⊢
  rw [hb, ha, show n + 36 = (n + 32) + 4 by ring, pow_add]
  have hf : (-2 : ZMod (n + 32)) ^ (n + 32) = -2 := by
    have := ZMod.pow_card (p := n + 32) (-2)
    exact this
  rw [hf]; ring

end OMA.A335571Aux

open OMA.S_oeis_a335571 in
theorem OMA.solution : type_of% @OMA.S_oeis_a335571.main := by
  intro H
  have hG : ¬ BddAbove {n : ℕ | OMA.A335571Aux.Good n} := by
    rintro ⟨M, hM⟩
    obtain ⟨n, hn, hg⟩ := OMA.A335571Aux.good_unbounded H (M + 1)
    have := hM hg
    omega
  intro hfin
  apply Set.infinite_of_not_bddAbove hG
  apply (hfin.image prime).subset
  intro n hn
  obtain ⟨h1, h2, h3, h4⟩ := OMA.A335571Aux.good_mem n hn
  exact ⟨_, ⟨h1, h2, h3⟩, h4⟩

-- The statement statements/oeis-a335571.lean is now merged upstream; this proof was re-checked against it (tools/check.sh: accepted).
