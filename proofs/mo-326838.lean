import OMAStatements.S_mo_326838

namespace MO326838Aux

open scoped ENNReal

abbrev L1 : Type := lp (fun _ : ℕ => ℝ) 1

theorem one_toReal : (1 : ℝ≥0∞).toReal = 1 := by simp

theorem summable_abs (x : L1) : Summable (fun i => |x i|) := by
  have h := (lp.memℓp x).summable (by rw [one_toReal]; norm_num)
  simpa [one_toReal, Real.norm_eq_abs] using h

theorem norm_eq (x : L1) : ‖x‖ = ∑' i, |x i| := by
  rw [lp.norm_eq_tsum_rpow (by rw [one_toReal]; norm_num)]
  simp [one_toReal, Real.norm_eq_abs]

theorem summable_x (x : L1) : Summable (fun i => x i) :=
  (summable_abs x).of_abs

theorem abs_apply_le (x : L1) (i : ℕ) : |x i| ≤ ‖x‖ := by
  have := lp.norm_apply_le_norm (by norm_num : (1 : ℝ≥0∞) ≠ 0) x i
  simpa [Real.norm_eq_abs] using this

/-- partial sums -/
def c (x : L1) (j : ℕ) : ℝ := ∑ i ∈ Finset.range (j + 1), x i

theorem abs_c_le (x : L1) (j : ℕ) : |c x j| ≤ ‖x‖ := by
  unfold c
  rw [norm_eq]
  calc |∑ i ∈ Finset.range (j + 1), x i| ≤ ∑ i ∈ Finset.range (j + 1), |x i| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑' i, |x i| := (summable_abs x).sum_le_tsum _ (fun i _ => abs_nonneg _)

theorem c_add (x x' : L1) (j : ℕ) : c (x + x') j = c x j + c x' j := by
  unfold c; rw [← Finset.sum_add_distrib]; rfl

theorem c_smul (a : ℝ) (x : L1) (j : ℕ) : c (a • x) j = a * c x j := by
  unfold c; simp [Finset.mul_sum]

theorem summable_term (x y : L1) : Summable (fun j => y j * c x j) := by
  apply Summable.of_norm_bounded (g := fun j => |y j| * ‖x‖) ((summable_abs y).mul_right _)
  intro j
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_mul_of_nonneg_left (abs_c_le x j) (abs_nonneg _)

/-- the pairing -/
noncomputable def B (x y : L1) : ℝ := ∑' j, y j * c x j

theorem abs_B_le (x y : L1) : |B x y| ≤ ‖x‖ * ‖y‖ := by
  unfold B
  have hs : Summable (fun j => |y j| * ‖x‖) := (summable_abs y).mul_right _
  calc |∑' j, y j * c x j| ≤ ∑' j, |y j * c x j| := by
        have := norm_tsum_le_tsum_norm (summable_term x y).norm
        simpa [Real.norm_eq_abs] using this
    _ ≤ ∑' j, |y j| * ‖x‖ := by
        apply (summable_term x y).abs.tsum_le_tsum _ hs
        intro j; rw [abs_mul]; exact mul_le_mul_of_nonneg_left (abs_c_le x j) (abs_nonneg _)
    _ = ‖x‖ * ‖y‖ := by rw [tsum_mul_right, ← norm_eq, mul_comm]

/-- linear in y -/
noncomputable def Ly (x : L1) : L1 →ₗ[ℝ] ℝ where
  toFun y := B x y
  map_add' y y' := by
    unfold B
    rw [← (summable_term x y).tsum_add (summable_term x y')]
    congr 1; ext j; simp [add_mul]
  map_smul' a y := by
    unfold B
    simp only [RingHom.id_apply, smul_eq_mul]
    rw [← tsum_mul_left]; congr 1; ext j; simp [mul_assoc]

/-- linear in x -/
noncomputable def Lx (y : L1) : L1 →ₗ[ℝ] ℝ where
  toFun x := B x y
  map_add' x x' := by
    unfold B
    rw [← (summable_term x y).tsum_add (summable_term x' y)]
    congr 1; ext j; rw [c_add]; ring
  map_smul' a x := by
    unfold B
    simp only [RingHom.id_apply, smul_eq_mul]
    rw [← tsum_mul_left]; congr 1; ext j; rw [c_smul]; ring

theorem cont_y (x : L1) : Continuous (fun y => B x y) :=
  (LinearMap.mkContinuous (Ly x) ‖x‖ (fun y => by
    show ‖B x y‖ ≤ ‖x‖ * ‖y‖
    rw [Real.norm_eq_abs]; exact abs_B_le x y)).continuous

theorem cont_x (y : L1) : Continuous (fun x => B x y) :=
  (LinearMap.mkContinuous (Lx y) ‖y‖ (fun x => by
    show ‖B x y‖ ≤ ‖y‖ * ‖x‖
    rw [Real.norm_eq_abs, mul_comm]; exact abs_B_le x y)).continuous

/-- the sum functional -/
noncomputable def Lsum : L1 →ₗ[ℝ] ℝ where
  toFun x := ∑' i, x i
  map_add' x x' := by
    rw [← (summable_x x).tsum_add (summable_x x')]; rfl
  map_smul' a x := by
    simp only [RingHom.id_apply, smul_eq_mul]
    rw [← tsum_mul_left]; rfl

theorem cont_sum : Continuous (fun x : L1 => ∑' i, x i) :=
  (LinearMap.mkContinuous Lsum 1 (fun x => by
    show ‖∑' i, x i‖ ≤ 1 * ‖x‖
    rw [one_mul, norm_eq, Real.norm_eq_abs]
    have := norm_tsum_le_tsum_norm (summable_x x).norm
    simpa [Real.norm_eq_abs] using this)).continuous

noncomputable def Lcoord (i : ℕ) : L1 →ₗ[ℝ] ℝ where
  toFun x := x i
  map_add' x x' := rfl
  map_smul' a x := rfl

theorem cont_coord (i : ℕ) : Continuous (fun x : L1 => x i) :=
  (LinearMap.mkContinuous (Lcoord i) 1 (fun x => by
    show ‖x i‖ ≤ 1 * ‖x‖
    rw [one_mul, Real.norm_eq_abs]; exact abs_apply_le x i)).continuous

/-- the infinite simplex -/
def Δ : Set L1 := {x | (∀ i, 0 ≤ x i) ∧ ∑' i, x i = 1}

noncomputable def e (n : ℕ) : L1 := lp.single 1 n (1 : ℝ)

theorem e_apply (n i : ℕ) : (e n : ℕ → ℝ) i = if i = n then 1 else 0 := by
  unfold e; rw [lp.single_apply]; simp [Pi.single_apply]

theorem e_mem (n : ℕ) : e n ∈ Δ := by
  refine ⟨fun i => ?_, ?_⟩
  · rw [e_apply]; split_ifs <;> norm_num
  · simp only [e_apply]; exact tsum_ite_eq n 1

theorem B_e_right (x : L1) (j : ℕ) : B x (e j) = c x j := by
  unfold B
  rw [tsum_eq_single j]
  · rw [e_apply]; simp
  · intro k hk; rw [e_apply]; simp [hk]

theorem c_e (i j : ℕ) : c (e i) j = if i ≤ j then 1 else 0 := by
  unfold c
  simp only [e_apply]
  rw [Finset.sum_ite_eq']
  simp [Finset.mem_range, Nat.lt_succ_iff]

theorem B_e_left (i : ℕ) (y : L1) : B (e i) y = ∑' m, y (m + i) := by
  unfold B
  have hs := summable_term (e i) y
  rw [← hs.sum_add_tsum_nat_add i]
  have h0 : ∑ j ∈ Finset.range i, y j * c (e i) j = 0 := by
    apply Finset.sum_eq_zero; intro j hj
    rw [Finset.mem_range] at hj
    rw [c_e, if_neg (by omega), mul_zero]
  rw [h0, zero_add]
  congr 1; ext m; rw [c_e, if_pos (by omega), mul_one]

theorem conv : Convex ℝ Δ := by
  intro x hx y hy a b ha hb hab
  refine ⟨fun i => ?_, ?_⟩
  · simp only [lp.coeFn_add, lp.coeFn_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have := hx.1 i; have := hy.1 i; positivity
  · simp only [lp.coeFn_add, lp.coeFn_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [((summable_x x).mul_left a).tsum_add ((summable_x y).mul_left b), tsum_mul_left,
      tsum_mul_left, hx.2, hy.2]
    linarith

theorem closed : IsClosed Δ := by
  have : Δ = (⋂ i, {x : L1 | 0 ≤ x i}) ∩ {x : L1 | ∑' i, x i = 1} := by
    ext x; simp [Δ, Set.mem_iInter]
  rw [this]
  exact (isClosed_iInter fun i => isClosed_le continuous_const (cont_coord i)).inter
    (isClosed_eq cont_sum continuous_const)

theorem norm_of_mem {x : L1} (hx : x ∈ Δ) : ‖x‖ = 1 := by
  rw [norm_eq, ← hx.2]; congr 1; ext i; exact abs_of_nonneg (hx.1 i)

theorem bdd : Bornology.IsVonNBounded ℝ Δ := by
  apply (NormedSpace.isVonNBounded_closedBall ℝ L1 1).subset
  intro x hx
  rw [Metric.mem_closedBall, dist_zero_right, norm_of_mem hx]

theorem dist_e (n m : ℕ) (h : n ≠ m) : 1 ≤ dist (e n) (e m) := by
  rw [dist_eq_norm]
  have := abs_apply_le (e n - e m) n
  simp only [lp.coeFn_sub, Pi.sub_apply, e_apply] at this
  simpa [h] using this

theorem not_cpt : ¬ IsCompact Δ := by
  intro hc
  obtain ⟨t, ht, hcov⟩ := Metric.totallyBounded_iff.1 hc.totallyBounded (1 / 2) (by norm_num)
  have hm : ∀ n, ∃ y ∈ t, e n ∈ Metric.ball y (1 / 2) := by
    intro n
    have := hcov (e_mem n)
    simpa only [Set.mem_iUnion, exists_prop] using this
  choose g hg hb using hm
  have : Finite t := ht.to_subtype
  obtain ⟨n, m, hnm, heq⟩ := Finite.exists_ne_map_eq_of_infinite (fun n => (⟨g n, hg n⟩ : t))
  have heq' : g n = g m := congrArg Subtype.val heq
  have h1 := hb n; have h2 := hb m
  rw [Metric.mem_ball] at h1 h2
  rw [heq'] at h1
  have := dist_triangle_right (e n) (e m) (g m)
  have := dist_e n m hnm
  linarith

theorem exists_big_c {x : L1} (hx : x ∈ Δ) : ∃ j, 3 / 4 ≤ c x j := by
  have ht := ((summable_x x).hasSum).tendsto_sum_nat
  rw [hx.2] at ht
  have := (ht.eventually (lt_mem_nhds (show (3 / 4 : ℝ) < 1 by norm_num))).exists_forall_of_atTop
  obtain ⟨N, hN⟩ := this
  exact ⟨N, (hN (N + 1) (by omega)).le⟩

theorem exists_small_tail {y : L1} (hy : y ∈ Δ) : ∃ i, ∑' m, y (m + i) ≤ 1 / 4 := by
  have ht := ((summable_x y).hasSum).tendsto_sum_nat
  rw [hy.2] at ht
  obtain ⟨N, hN⟩ := (ht.eventually (lt_mem_nhds (show (3 / 4 : ℝ) < 1 by norm_num))).exists_forall_of_atTop
  refine ⟨N, ?_⟩
  have h := (summable_x y).sum_add_tsum_nat_add N
  rw [hy.2] at h
  have := hN N le_rfl
  linarith

end MO326838Aux

open MO326838Aux in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_326838.main) := by
  intro h
  have key := h L1 L1 Δ Δ conv conv closed closed bdd bdd not_cpt not_cpt
    (fun x y => B x.1 y.1)
    (fun x => ⟨(cont_y x.1).comp continuous_subtype_val, Ly x.1, fun y => rfl⟩)
    (fun y => ⟨(cont_x y.1).comp continuous_subtype_val, Lx y.1, fun x => rfl⟩)
  have h1 : ((3 / 4 : ℝ) : EReal) ≤ ⨅ x : Δ, ⨆ y : Δ, ((B x.1 y.1 : ℝ) : EReal) := by
    refine le_iInf fun x => ?_
    obtain ⟨j, hj⟩ := exists_big_c x.2
    refine le_iSup_of_le ⟨e j, e_mem j⟩ ?_
    rw [EReal.coe_le_coe_iff, B_e_right]; exact hj
  have h2 : (⨆ y : Δ, ⨅ x : Δ, ((B x.1 y.1 : ℝ) : EReal)) ≤ ((1 / 4 : ℝ) : EReal) := by
    refine iSup_le fun y => ?_
    obtain ⟨i, hi⟩ := exists_small_tail y.2
    refine iInf_le_of_le ⟨e i, e_mem i⟩ ?_
    rw [EReal.coe_le_coe_iff, B_e_left]; exact hi
  rw [key] at h1
  have h3 := h1.trans h2
  rw [EReal.coe_le_coe_iff] at h3
  norm_num at h3
