import Mathlib

noncomputable section

namespace OMA.S_mo_402126

open Finset

/-- Pair the exponents j and L-j, counting both endpoints once. -/
private lemma geom_endpoint (L : ℕ) (r : ℝ) (hr : 0 ≤ r) :
    (∑ j ∈ range L, r ^ j) * (r + 1) ≤ (L : ℝ) * (r ^ L + 1) := by
  calc
    _ = ∑ j ∈ range L, (r ^ (L - 1 - j) * r + r ^ j) := by
      rw [sum_add_distrib, ← sum_mul, sum_range_reflect (fun j => r ^ j), mul_add, mul_one]
    _ ≤ ∑ _j ∈ range L, (r ^ L + 1) := by
      refine sum_le_sum fun j hj => ?_
      have hj' := mem_range.mp hj
      let k := L - 1 - j + 1
      have hk : k + j = L := by unfold k; omega
      rw [← pow_succ]
      change r ^ k + r ^ j ≤ r ^ L + 1
      have he : r ^ k * r ^ j = r ^ L := by rw [← pow_add, hk]
      have hp : 0 ≤ (r ^ k - 1) * (r ^ j - 1) := by
        rcases le_total r 1 with h | h
        · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (pow_le_one₀ hr h))
            (sub_nonpos.mpr (pow_le_one₀ hr h))
        · exact mul_nonneg (sub_nonneg.mpr (one_le_pow₀ h)) (sub_nonneg.mpr (one_le_pow₀ h))
      linarith
    _ = _ := by simp [mul_add]

private lemma geom_interpolate (l s r u x : ℝ) (hl : 1 ≤ l) (hs : 0 ≤ s)
    (hr : 0 ≤ r) (hx : |x| ≤ 1) (hp : s * (r - 1) = u - 1)
    (hm : s * (r + 1) ≤ l * (u + 1)) :
    s ^ 2 * (r ^ 2 + 1 - 2 * r * x) ≤ l ^ 2 * (u ^ 2 + 1 - 2 * u * x) := by
  have hs' : 0 ≤ s * (r + 1) := by positivity
  have h1 : (s * (r - 1)) ^ 2 ≤ (l * (u - 1)) ^ 2 := by
    rw [hp, mul_pow]
    exact le_mul_of_one_le_left (sq_nonneg _) (one_le_pow₀ hl)
  have h2 : (s * (r + 1)) ^ 2 ≤ (l * (u + 1)) ^ 2 :=
    (sq_le_sq₀ hs' (hs'.trans hm)).mpr hm
  obtain ⟨hx₁, hx₂⟩ := abs_le.mp hx
  have ha := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 1 + x by linarith)
  have hb := mul_le_mul_of_nonneg_left h2 (sub_nonneg.mpr hx₂)
  linarith only [ha, hb]

lemma regular_geom (L : ℕ) (hL : 1 ≤ L) (r : ℝ) (hr : 0 ≤ r) (z : ℂ) (hz : ‖z‖ = 1) :
    (∑ j ∈ range L, r ^ j) * ‖z * r - 1‖ ≤ (L : ℝ) * ‖(r : ℂ) ^ L - z‖ := by
  have hz' : Complex.normSq z = 1 := by rw [← Complex.sq_norm, hz, one_pow]
  have hx : |z.re| ≤ 1 := hz ▸ Complex.abs_re_le_norm z
  have hs : 0 ≤ ∑ j ∈ range L, r ^ j := sum_nonneg fun _ _ => by positivity
  have ha : ‖z * r - 1‖ ^ 2 = r ^ 2 + 1 - 2 * r * z.re := by
    rw [Complex.sq_norm, Complex.normSq_sub, Complex.normSq_mul, hz', Complex.normSq_ofReal]
    simp [Complex.mul_re]
    ring
  have hb : ‖(r : ℂ) ^ L - z‖ ^ 2 = (r ^ L) ^ 2 + 1 - 2 * r ^ L * z.re := by
    rw [Complex.sq_norm, Complex.normSq_sub, ← Complex.ofReal_pow, Complex.normSq_ofReal,
      hz', Complex.re_ofReal_mul, Complex.conj_re]
    ring
  apply (sq_le_sq₀ (by positivity) (by positivity)).mp
  rw [mul_pow, mul_pow, ha, hb]
  exact geom_interpolate _ _ _ _ _ (by exact_mod_cast hL) hs hr hx
    (geom_sum_mul r L) (geom_endpoint L r hr)



section Cyclic
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma shift_difference_bound (L : ℕ) (hL : 1 ≤ L) (r : ℝ) (hr : 0 ≤ r)
    (x y : E) (he : ‖y‖ = ‖x‖) :
    (∑ j ∈ range L, r^j) * ‖x - r • y‖ ≤ (L : ℝ) * ‖y - (r^L) • x‖ := by
  by_cases hx : x = 0
  · subst x
    have hy : y = 0 := norm_eq_zero.mp (he.trans norm_zero)
    simp [hy]
  have hp : 0 < ‖x‖^2 := pow_pos (norm_pos_iff.mpr hx) _
  let t := inner ℝ x y / ‖x‖^2
  have ht : |t| ≤ 1 := by
    unfold t
    rw [abs_div, abs_of_pos hp, div_le_iff₀ hp, one_mul]
    simpa [he, sq] using abs_real_inner_le_norm x y
  have hs : 0 ≤ ∑ j ∈ range L, r^j := sum_nonneg fun i _ => by positivity
  have h := geom_interpolate L _ r (r^L) t (by exact_mod_cast hL) hs hr ht
    (geom_sum_mul r L) (geom_endpoint L r hr)
  have hh := mul_le_mul_of_nonneg_right h hp.le
  have hti : t * ‖x‖^2 = inner ℝ x y := div_mul_cancel₀ _ hp.ne'
  apply (sq_le_sq₀ (by positivity) (by positivity)).mp
  rw [mul_pow, mul_pow, norm_sub_sq_real, norm_sub_sq_real, real_inner_smul_right,
    real_inner_smul_right, real_inner_comm x y, norm_smul, norm_smul, Real.norm_eq_abs,
    Real.norm_eq_abs, abs_of_nonneg hr, abs_of_nonneg (pow_nonneg hr L), he, ← hti]
  linarith only [hh]

private lemma cyclic_lower_aux (L : ℕ) (hL : 1 ≤ L) (r : ℝ) (hr : 0 ≤ r)
    (hne : r ≠ 1) (P : Module.End ℝ E) (hP : ∀ a, ‖P a‖ = ‖a‖)
    (hpow : P ^ (L+1) = 1) (a : E) :
    (∑ j ∈ range L, r ^ j) * ‖a‖ ≤ (L : ℝ) * ‖∑ j ∈ range L, r^j • (P^j) a‖ := by
  let U : Module.End ℝ E := r • P
  have hneq : 1 - r^(L+1) ≠ 0 := by
    apply sub_ne_zero.mpr
    rcases hne.lt_or_gt with h|h
    · exact (pow_lt_one₀ hr h (Nat.succ_ne_zero L)).ne'
    · exact (one_lt_pow₀ h (Nat.succ_ne_zero L)).ne
  let b := (1 - r^(L+1))⁻¹ • a
  let x := (∑ j ∈ range (L+1), U^j) b
  have ha : (1 - U) x = a := by
    change (1 - U) ((∑ j ∈ range (L+1), U^j) b) = a
    rw [← Module.End.mul_apply, mul_neg_geom_sum, show U = r • P from rfl, smul_pow,
      hpow, LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply]
    have hb : (1 - r^(L+1)) • b = a := smul_inv_smul₀ hneq a
    rwa [sub_smul, one_smul] at hb
  have hu : ((∑ j ∈ range L, U^j) a) = x - (r^L) • ((P^L) x) := by
    rw [← ha, ← Module.End.mul_apply, geom_sum_mul_neg, show U = r • P from rfl,
      smul_pow, LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply]
  have hv : ‖∑ j ∈ range L, r^j • (P^j) a‖ = ‖P x - (r^L) • x‖ := by
    have hu' : (∑ j ∈ range L, U^j) a = ∑ j ∈ range L, r^j • (P^j) a := by
      simp only [U, LinearMap.sum_apply, smul_pow, LinearMap.smul_apply]
    rw [← hu', hu, ← hP, map_sub, map_smul, ← Module.End.mul_apply P (P^L), ← pow_succ',
      hpow, Module.End.one_apply]
  rw [hv, ← ha]
  exact shift_difference_bound L hL r hr x (P x) (hP x)


open Filter Topology

/-- Lower estimate for geometric sums of a cyclic shift on any real
    inner product space. This covers both scalar and vector entries. -/
theorem cyclic_lower (L : ℕ) (hL : 1 ≤ L) (r : ℝ) (hr : 0 ≤ r)
    (P : Module.End ℝ E) (hP : ∀ a, ‖P a‖ = ‖a‖)
    (hpow : P ^ (L+1) = 1) (a : E) :
    (∑ j ∈ range L, r ^ j) * ‖a‖ ≤ (L : ℝ) * ‖∑ j ∈ range L, r^j • (P^j) a‖ := by
  by_cases h : r = 1
  · subst r
    let f (x : ℝ) := (∑ j ∈ range L, x^j) * ‖a‖
    let g (x : ℝ) := (L : ℝ) * ‖∑ j ∈ range L, x^j • (P^j) a‖
    have hf : Continuous f := by unfold f; fun_prop
    have hg : Continuous g := by unfold g; fun_prop
    apply le_of_tendsto_of_tendsto
      (hf.continuousWithinAt (s := Set.Ioi 1) (x := 1))
      (hg.continuousWithinAt (s := Set.Ioi 1) (x := 1))
    filter_upwards [self_mem_nhdsWithin] with x hx
    have hx' : 1 < x := hx
    exact cyclic_lower_aux L hL x (zero_le_one.trans hx'.le) hx'.ne' P hP hpow a
  exact cyclic_lower_aux L hL r hr h P hP hpow a

theorem cyclic_upper (L : ℕ) (r : ℝ) (hr : 0 ≤ r)
    (P : Module.End ℝ E) (hP : ∀ a, ‖P a‖ = ‖a‖) (a : E) :
    ‖∑ j ∈ range L, r^j • (P^j) a‖ ≤ (∑ j ∈ range L, r^j) * ‖a‖ := by
  rw [sum_mul]
  refine (norm_sum_le _ _).trans (le_of_eq (sum_congr rfl fun i hi => ?_))
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hr i)]
  congr 1
  clear hi
  induction i with
  | zero => simp
  | succ i ih => rw [pow_succ', Module.End.mul_apply, hP, ih]




/-- The normalized displacement operator has norm at most L whenever it
    preserves the norms of the geometric window sums. -/
theorem cyclic_response_bound {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (L : ℕ) (hL : 1 ≤ L) (r : ℝ) (hr : 0 ≤ r)
    (P : Module.End ℝ E) (hP : ∀ a, ‖P a‖ = ‖a‖)
    (Q : Module.End ℝ F) (hQ : ∀ b, ‖Q b‖ = ‖b‖)
    (hpow : Q ^ (L+1) = 1) (B : E →L[ℝ] F)
    (hwindow : ∀ a, ‖∑ j ∈ range L, r^j • (Q^j) (B a)‖ =
      ‖∑ j ∈ range L, r^j • (P^j) a‖) :
    ‖B‖ ≤ (L : ℝ) := by
  have hs : 0 < ∑ j ∈ range L, r ^ j := by
    refine sum_pos' (fun j _ => pow_nonneg hr j) ⟨0, mem_range.mpr hL, ?_⟩
    simp
  refine B.opNorm_le_bound (by positivity) fun a => ?_
  apply le_of_mul_le_mul_left _ hs
  refine (cyclic_lower L hL r hr Q hQ hpow (B a)).trans ?_
  rw [hwindow, mul_left_comm _ (L : ℝ)]
  exact mul_le_mul_of_nonneg_left (cyclic_upper L r hr P hP a) (by positivity)

end Cyclic
open Polynomial

def stepShift (E : Type) [AddCommGroup E] [Module ℝ E] :
    Module.End ℝ (ℤ → E) where
  toFun f n := f (n+1)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma stepShift_pow {E : Type} [AddCommGroup E] [Module ℝ E]
    (j : ℕ) (f : ℤ → E) (n : ℤ) :
    (stepShift E ^ j) f n = f (n + j) := by
  induction j generalizing n with
  | zero => simp
  | succ j ih =>
    rw [pow_succ', Module.End.mul_apply]
    change (stepShift E ^ j) f (n+1) = _
    rw [ih]
    congr 1
    omega

/-- Existence of the polynomial used to generate the displacement sequence. -/
theorem window_divides (L : ℕ) :
    (∑ j ∈ Finset.range L, (X : ℝ[X]) ^ j) ∣
      (∑ j ∈ Finset.range L, (X ^ (L+1) : ℝ[X]) ^ j) := by
  let H := ∑ j ∈ Finset.range L, (X : ℝ[X]) ^ j
  have h : H ∣ (X ^ (L+1) : ℝ[X]) - X := by
    refine ⟨(X - 1) * X, ?_⟩
    unfold H
    rw [← mul_assoc, geom_sum_mul, pow_succ]
    ring
  have h' := dvd_add (Finset.dvd_sum (s := Finset.range L) (fun j _ =>
    h.trans (sub_dvd_pow_sub_pow _ _ j))) (dvd_refl H)
  rw [Finset.sum_sub_distrib] at h'
  unfold H at h'
  rw [sub_add_cancel] at h'
  exact h'

/-- The finite filter enforces exactly the time and position equations
    between releasing a star and the next pickup of the same star. -/
theorem pickup_identity {E : Type} [AddCommGroup E] [Module ℝ E]
    (L : ℕ) (Q : ℝ[X])
    (hQ : (∑ j ∈ Finset.range L, (X : ℝ[X]) ^ j) * Q =
      ∑ j ∈ Finset.range L, (X ^ (L+1) : ℝ[X]) ^ j)
    (v : ℤ → E) (hv : Function.Periodic v ((L : ℤ) + 1))
    (η : ℤ → ℝ) (n : ℤ) :
    let δ (i : ℤ) := ∑ k ∈ Finset.range L, η (i + ((L : ℤ)+1) * k)
    let w := aeval (stepShift E) Q (fun i =>
      (∑ j ∈ Finset.range L, η (i+j)) • v (i-1))
    (∑ j ∈ Finset.range L, w (n+j)) =
      (∑ j ∈ Finset.range L, δ (n+j)) • v (n-1) := by
  let f (i : ℤ) := (∑ j ∈ Finset.range L, η (i+j)) • v (i-1)
  have h := congrArg (fun R : ℝ[X] => aeval (stepShift E) R f n) hQ
  simp only [map_mul, map_pow, map_sum, aeval_X, Module.End.mul_apply,
    LinearMap.sum_apply, Finset.sum_apply, ← pow_mul, stepShift_pow] at h
  refine h.trans ?_
  change (∑ k ∈ Finset.range L, f (n + ↑((L+1)*k))) = _
  unfold f
  simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  rw [Finset.sum_comm, Finset.sum_smul]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [show n + ((L : ℤ)+1) * k - 1 = n-1 + k • ((L : ℤ)+1) by simp; ring,
    hv.nsmul k (n-1)]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [add_right_comm]

open scoped NNReal
open Set

/-- Periodic weights for a continuous family of displacement operators.
    The parameter space may in particular be the closed unit interval. -/
theorem continuous_weights {X E ι : Type} [TopologicalSpace X] [CompactSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype ι]
    (B : X → EuclideanSpace ℝ ι →L[ℝ] PiLp 2 (fun _ : ι => E))
    (hB : Continuous B) (L g : ℝ) (hL : 0 ≤ L) (hg : L < g)
    (hbound : ∀ x, ‖B x‖ ≤ L) :
    ∃ d : X → EuclideanSpace ℝ ι, Continuous d ∧
      ∀ x i, 1 ≤ d x i ∧ g * d x i - ‖B x (d x) i‖ = g := by
  have gp : 0 < g := hL.trans_lt hg
  let F : C(X, EuclideanSpace ℝ ι) → C(X, EuclideanSpace ℝ ι) :=
    fun f => ⟨fun x => WithLp.toLp 2 (fun i => 1 + ‖B x (f x) i‖ / g), by
      apply (PiLp.continuous_toLp 2 _).comp
      apply continuous_pi
      intro i
      exact continuous_const.add ((((PiLp.continuous_apply 2 _ i).comp
        (hB.clm_apply f.continuous)).norm).div_const g)⟩
  let k : ℝ≥0 := ⟨L / g, by positivity⟩
  have hc : ContractingWith k F := by
    refine ⟨show L / g < 1 from (div_lt_one gp).mpr hg, LipschitzWith.of_dist_le_mul ?_⟩
    intro f h
    rw [dist_eq_norm, dist_eq_norm]
    change ‖F f - F h‖ ≤ L / g * ‖f - h‖
    apply (ContinuousMap.norm_le _ (by positivity)).mpr
    intro x
    calc
      _ ≤ ‖g⁻¹ • (B x ((f-h) x))‖ := by
        rw [PiLp.norm_eq_of_L2, PiLp.norm_eq_of_L2]
        apply Real.sqrt_le_sqrt
        refine Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) ?_ 2
        change ‖(1 + ‖B x (f x) i‖ / g) - (1 + ‖B x (h x) i‖ / g)‖ ≤
          ‖g⁻¹ • (B x (f x - h x) i)‖
        rw [add_sub_add_left_eq_sub, ← sub_div, norm_div, norm_smul,
          norm_inv, Real.norm_eq_abs g, abs_of_pos gp, Real.norm_eq_abs, map_sub,
          PiLp.sub_apply, div_eq_mul_inv, mul_comm]
        exact mul_le_mul_of_nonneg_left (abs_norm_sub_norm_le _ _) (by positivity)
      _ ≤ _ := by
        rw [norm_smul, norm_inv, Real.norm_eq_abs g, abs_of_pos gp, div_eq_mul_inv,
          mul_comm L, mul_assoc]
        exact mul_le_mul_of_nonneg_left ((B x).le_opNorm _ |>.trans
          (mul_le_mul (hbound x) ((f-h).norm_coe_le_norm x) (norm_nonneg _) hL))
          (by positivity)
  obtain ⟨d, hd⟩ := (show ∃ d, F d = d from ⟨_, hc.fixedPoint_isFixedPt⟩)
  refine ⟨d, d.continuous, fun x i => ?_⟩
  have hi : 1 + ‖B x (d x) i‖ / g = d x i :=
    congrArg (fun f : C(X, EuclideanSpace ℝ ι) => f x i) hd
  constructor
  · exact hi ▸ le_add_of_nonneg_right (by positivity)
  · field_simp at hi
    linarith

/-- A weighted block polynomial. Its constant inputs give geometric progressions
    after the periodic weight has been factored out. -/
def weightedBlock {ι : Type} (m : ℕ) (d : ι → unitInterval → ℝ)
    (label : ι → ℕ → ι) (i : ι) (u : Fin (m+1) → unitInterval) (j : Fin (m+1)) : ℝ :=
  d (label i j.val) (u j) *
    (∏ k ∈ Finset.range j.val, (u (Fin.ofNat (m+1) k) : ℝ)) *
    (∏ k ∈ Finset.Ico j.val m, (1 - (u (Fin.ofNat (m+1) k) : ℝ)))

theorem weightedBlock_neighborhood {ι : Type} [Finite ι]
    (m : ℕ) (d : ι → unitInterval → ℝ) (hd : ∀ i, Continuous (d i))
    (label : ι → ℕ → ι)
    (F : ι → (Fin (m+1) → ℝ) → ℝ) (hF : ∀ i, Continuous (F i))
    (hdiag : ∀ i (x : unitInterval), 0 < F i (fun j =>
      d (label i j.val) x * (x : ℝ)^j.val * (1 - (x : ℝ))^(m-j.val))) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ (u : Fin (m+1) → unitInterval) (x : unitInterval),
      (∀ j, dist (u j) x < ε) → ∀ i, 0 < F i (weightedBlock m d label i u) := by
  let Δ : unitInterval → Fin (m+1) → unitInterval := fun x _ => x
  let V : ι → Set (Fin (m+1) → unitInterval) :=
    fun i => {u | 0 < F i (weightedBlock m d label i u)}
  have hopen : IsOpen (⋂ i, V i) := by
    refine isOpen_iInter_of_finite fun i =>
      isOpen_lt continuous_const ((hF i).comp ?_)
    apply continuous_pi
    intro j
    unfold weightedBlock
    fun_prop
  have hsub : range Δ ⊆ ⋂ i, V i := by
    rintro _ ⟨x, rfl⟩
    refine mem_iInter.mpr (fun i => ?_)
    change 0 < F i (weightedBlock m d label i (Δ x))
    convert hdiag i x using 3
    simp [weightedBlock, Δ, Nat.card_Ico]
  obtain ⟨ε, hε, h⟩ := (isCompact_range (show Continuous Δ by unfold Δ; fun_prop)).exists_thickening_subset_open hopen hsub
  refine ⟨ε, hε, fun u x hx => mem_iInter.mp (h ?_)⟩
  exact Metric.mem_thickening_iff.mpr ⟨Δ x, mem_range_self _, (dist_pi_lt_iff hε).mpr hx⟩

def timeProfile (A K : ℝ) (n : ℕ) : unitInterval :=
  Set.projIcc 0 1 zero_le_one ((A - n) / K)

lemma timeProfile_dist (A K : ℝ) (hK : 0 < K) (n j : ℕ) :
    dist (timeProfile A K (n+j)) (timeProfile A K n) ≤ j / K := by
  rw [Subtype.dist_eq, Real.dist_eq]
  simp only [timeProfile, Set.coe_projIcc, Nat.cast_add]
  generalize (n : ℝ) = a
  have hj : 0 ≤ (j : ℝ) / K := by positivity
  rw [show (A - (a + (j : ℝ))) / K = (A - a) / K - (j : ℝ) / K by ring]
  generalize (A - a) / K = b
  rw [abs_le]
  constructor <;> simp only [max_def, min_def] <;> split_ifs <;> linarith


/-- The positive common factor in each block of the finite sequence. -/
lemma weighted_block_factor {ι : Type}
    (m M : ℕ) (d : ι → unitInterval → ℝ) (label : ι → ℕ → ι)
    (p : ℕ → ι) (hp : ∀ n j, p (n+j) = label (p n) j)
    (x : ℕ → unitInterval) (n : ℕ) (hn : n ≤ M) (j : Fin (m+1)) :
    d (p (n+j.val)) (x (n+j.val)) *
      (∏ k ∈ Finset.range (n+j.val), (x k : ℝ)) *
      (∏ k ∈ Finset.Ico (n+j.val) (M+m), (1 - (x k : ℝ))) =
    ((∏ k ∈ Finset.range n, (x k : ℝ)) *
      ∏ k ∈ Finset.Ico (n+m) (M+m), (1 - (x k : ℝ))) *
      weightedBlock m d label (p n) (fun t => x (n+t.val)) j := by
  have hj : j.val ≤ m := by omega
  have hleft : (∏ k ∈ Finset.range j.val,
      (x (n+(Fin.ofNat (m+1) k).val) : ℝ)) =
      ∏ k ∈ Finset.range j.val, (x (n+k) : ℝ) := by
    refine Finset.prod_congr rfl fun k hk => ?_
    have hlt := Finset.mem_range.mp hk
    rw [show (Fin.ofNat (m+1) k).val = k from Nat.mod_eq_of_lt (by omega)]
  have hright : (∏ k ∈ Finset.Ico j.val m,
      (1 - (x (n+(Fin.ofNat (m+1) k).val) : ℝ))) =
      ∏ k ∈ Finset.Ico (n+j.val) (n+m), (1 - (x k : ℝ)) := by
    rw [add_comm n j.val, add_comm n m, ← Finset.prod_Ico_add]
    refine Finset.prod_congr rfl fun k hk => ?_
    have hlt := (Finset.mem_Ico.mp hk).2
    rw [show (Fin.ofNat (m+1) k).val = k from Nat.mod_eq_of_lt (by omega)]
  unfold weightedBlock
  rw [hp, Finset.prod_range_add, hleft, hright,
    ← Finset.prod_Ico_consecutive _ (Nat.add_le_add_left hj n) (Nat.add_le_add_right hn m)]
  ring


/-- Localization of the cyclic geometric profiles. A strict homogeneous speed
    inequality for all weighted geometric blocks yields a *single finite*
    input satisfying the inequality in every nontrivial window, including
    the two ends. The length can be taken arbitrarily large. -/
theorem finite_localization {ι : Type} [Finite ι]
    (m B : ℕ) (d : ι → unitInterval → ℝ) (hd : ∀ i, Continuous (d i))
    (hdpos : ∀ i x, 0 < d i x)
    (label : ι → ℕ → ι) (p : ℕ → ι) (hp : ∀ n j, p (n+j) = label (p n) j)
    (F : ι → (Fin (m+1) → ℝ) → ℝ) (hF : ∀ i, Continuous (F i))
    (hscale : ∀ i u (c : ℝ), 0 < c → 0 < F i u → 0 < F i (fun j => c * u j))
    (hdiag : ∀ i (x : unitInterval), 0 < F i (fun j =>
      d (label i j.val) x * (x : ℝ)^j.val * (1 - (x : ℝ))^(m-j.val))) :
    ∃ (M : ℕ) (η : ℕ → ℝ), B < M ∧ m ≤ M ∧
      (∀ n, n < m ∨ M < n → η n = 0) ∧ (∀ n, m ≤ n → n ≤ M → 0 < η n) ∧
      ∀ n, n ≤ M → 0 < F (p n) (fun j => η (n+j.val)) := by
  obtain ⟨ε, hε, he⟩ := weightedBlock_neighborhood m d hd label F hF hdiag
  obtain ⟨R, hR⟩ := exists_nat_gt ((m : ℝ) / ε)
  let K := R + B + 1
  let M := K + m
  have hKm : (m : ℝ) < ε * ((K : ℝ) + 1) := by
    have hx := (div_lt_iff₀ hε).mp hR
    have hy : (R : ℝ) < (K : ℝ) + 1 := by dsimp [K]; push_cast; linarith
    exact hx.trans_le (by rw [mul_comm]; exact mul_le_mul_of_nonneg_left hy.le hε.le)
  have hK : 0 < (K : ℝ) + 1 := by positivity
  let x := timeProfile M ((K : ℝ) + 1)
  have hx0 : (x M : ℝ) = 0 := by simp [x, timeProfile]
  have hx1 (j : ℕ) (hj : j < m) : (x j : ℝ) = 1 := by
    have h : 1 ≤ ((M : ℝ) - j) / (K + 1) := by
      rw [le_div_iff₀ hK, one_mul, le_sub_iff_add_le]
      exact_mod_cast show K + 1 + j ≤ M by dsimp [M]; omega
    simp [x, timeProfile, Set.coe_projIcc, min_eq_left h]
  have hxpos (j : ℕ) (hj : j < M) : 0 < (x j : ℝ) := by
    have h : 0 < (M : ℝ) - j := sub_pos.mpr (by exact_mod_cast hj)
    exact lt_max_of_lt_right (lt_min zero_lt_one (div_pos h hK))
  have hxlt (j : ℕ) (hj : m ≤ j) : 0 < 1 - (x j : ℝ) := by
    have h : ((M : ℝ) - j) / (K + 1) < 1 := by
      rw [div_lt_iff₀ hK, one_mul, sub_lt_iff_lt_add]
      exact_mod_cast show M < K + 1 + j by dsimp [M]; omega
    exact sub_pos.mpr (max_lt zero_lt_one (min_lt_of_right_lt h))
  let η (n : ℕ) := d (p n) (x n) *
    (∏ k ∈ Finset.range n, (x k : ℝ)) *
    (∏ k ∈ Finset.Ico n (M+m), (1 - (x k : ℝ)))
  refine ⟨M, η, by dsimp [M, K]; omega, by dsimp [M]; omega, ?_, ?_, ?_⟩
  · intro n hn
    unfold η
    rcases hn with hn | hn
    · rw [Finset.prod_eq_zero (s := Finset.Ico n (M+m)) (i := n)
        (Finset.mem_Ico.mpr ⟨le_rfl, by dsimp [M]; omega⟩)
        (show 1 - (x n : ℝ) = 0 by rw [hx1 n hn, sub_self]), mul_zero]
    · rw [Finset.prod_eq_zero (Finset.mem_range.mpr hn) hx0, mul_zero, zero_mul]
  · intro n hm hn
    exact mul_pos (mul_pos (hdpos _ _) (Finset.prod_pos fun k hk =>
      hxpos k ((Finset.mem_range.mp hk).trans_le hn)))
      (Finset.prod_pos fun k hk => hxlt k (hm.trans (Finset.mem_Ico.mp hk).1))
  · intro n hn
    let u : Fin (m+1) → unitInterval := fun j => x (n+j.val)
    have hdist (j : Fin (m+1)) : dist (u j) (x n) < ε := by
      refine (timeProfile_dist M _ hK n j.val).trans_lt ((div_lt_iff₀ hK).mpr ?_)
      have hj : (j.val : ℝ) ≤ m := by exact_mod_cast show j.val ≤ m from Nat.le_of_lt_succ j.isLt
      exact hj.trans_lt hKm
    have hpre : 0 < ∏ k ∈ Finset.range n, (x k : ℝ) :=
      Finset.prod_pos fun k hk => hxpos k ((Finset.mem_range.mp hk).trans_le hn)
    have hsuf : 0 < ∏ k ∈ Finset.Ico (n+m) (M+m), (1 - (x k : ℝ)) :=
      Finset.prod_pos fun k hk => hxlt k ((Nat.le_add_left m n).trans (Finset.mem_Ico.mp hk).1)
    unfold η
    simp_rw [weighted_block_factor m M d label p hp x n hn]
    exact hscale _ _ _ (mul_pos hpre hsuf) (he u (x n) hdist (p n))


/-- Finite profile theorem. D and W return the duration and displacement at
    a residue from a block of inputs. It suffices to verify their action on
    geometric blocks and the cyclic window norm identity. The ratio at
    either endpoint can be chosen zero as the response there is isometric. -/
theorem finite_speed_profile {ι E : Type} [Fintype ι] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E]
    (m A : ℕ) (label : ι → ℕ → ι) (p : ℕ → ι)
    (hp : ∀ n j, p (n+j) = label (p n) j)
    (D : ι → (Fin (m+1) → ℝ) →L[ℝ] ℝ)
    (W : ι → (Fin (m+1) → ℝ) →L[ℝ] E)
    (B : unitInterval → EuclideanSpace ℝ ι →L[ℝ] PiLp 2 (fun _ : ι => E))
    (hB : Continuous B) (L : ℕ) (g : ℝ) (hL : 1 ≤ L) (hg : (L : ℝ) < g)
    (P : Module.End ℝ (EuclideanSpace ℝ ι)) (hP : ∀ a, ‖P a‖ = ‖a‖)
    (Q : Module.End ℝ (PiLp 2 (fun _ : ι => E))) (hQ : ∀ a, ‖Q a‖ = ‖a‖)
    (hpow : Q ^ (L+1) = 1)
    (hwindow : ∀ x, ∃ r : ℝ, 0 ≤ r ∧ ∀ a,
      ‖∑ j ∈ Finset.range L, r^j • (Q^j) (B x a)‖ =
      ‖∑ j ∈ Finset.range L, r^j • (P^j) a‖)
    (c : unitInterval → ℝ) (hc : ∀ x, 0 < c x)
    (hD : ∀ (v : EuclideanSpace ℝ ι) i (x : unitInterval), D i (fun j =>
      v (label i j.val) * (x : ℝ)^j.val * (1 - (x : ℝ))^(m-j.val)) = c x * v i)
    (hW : ∀ (v : EuclideanSpace ℝ ι) i (x : unitInterval), W i (fun j =>
      v (label i j.val) * (x : ℝ)^j.val * (1 - (x : ℝ))^(m-j.val)) =
        c x • B x v i) :
    ∃ (M : ℕ) (η : ℕ → ℝ), A < M ∧ m ≤ M ∧
      (∀ n, n < m ∨ M < n → η n = 0) ∧ (∀ n, m ≤ n → n ≤ M → 0 < η n) ∧
      ∀ n, n ≤ M →
        0 < D (p n) (fun j => η (n+j.val)) ∧
        ‖W (p n) (fun j => η (n+j.val))‖ < g * D (p n) (fun j => η (n+j.val)) := by
  have hbound (x : unitInterval) : ‖B x‖ ≤ (L : ℝ) := by
    obtain ⟨r, hr, h⟩ := hwindow x
    exact cyclic_response_bound L hL r hr P hP Q hQ hpow (B x) h
  have hL0 : 0 ≤ (L : ℝ) := by positivity
  have gp := hL0.trans_lt hg
  obtain ⟨d, hd, hdval⟩ := continuous_weights B hB L g hL0 hg hbound
  let F (i : ι) (u : Fin (m+1) → ℝ) := g * D i u - ‖W i u‖
  have hF (i : ι) : Continuous (F i) := by unfold F; fun_prop
  have hscale (i : ι) (u : Fin (m+1) → ℝ) (a : ℝ) (ha : 0 < a) (hu : 0 < F i u) :
      0 < F i (fun j => a * u j) := by
    change 0 < g * D i (a • u) - ‖W i (a • u)‖
    rw [map_smul, map_smul, norm_smul, Real.norm_eq_abs, abs_of_pos ha, smul_eq_mul,
      mul_left_comm g a, ← mul_sub]
    exact mul_pos ha hu
  have hdiag (i : ι) (x : unitInterval) : 0 < F i (fun j =>
      d x (label i j.val) * (x : ℝ)^j.val * (1 - (x : ℝ))^(m-j.val)) := by
    unfold F
    rw [hD, hW, norm_smul, Real.norm_eq_abs, abs_of_pos (hc x), mul_left_comm g,
      ← mul_sub, (hdval x i).2]
    exact mul_pos (hc x) gp
  obtain ⟨M, η, ha, hm, hz, hpos, hf⟩ := finite_localization m A
    (fun i x => d x i) (fun i => (PiLp.continuous_apply 2 _ i).comp hd)
    (fun i x => zero_lt_one.trans_le (hdval x i).1) label p hp F hF hscale hdiag
  refine ⟨M, η, ha, hm, hz, hpos, fun n hn => ?_⟩
  have hs := sub_pos.mp (hf n hn)
  exact ⟨pos_of_mul_pos_right ((norm_nonneg _).trans_lt hs) gp.le, hs⟩

end OMA.S_mo_402126

