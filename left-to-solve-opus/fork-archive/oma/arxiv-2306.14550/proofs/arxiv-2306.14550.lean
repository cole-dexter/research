import OMAStatements.S_arxiv_2306_14550

/-! Non-injectivity of the time-focused adaptive transform: an explicit collision
between a bump f0 and f0 / sqrt 2, separated by the focus on (-1, 1). -/

namespace OMA.Aux230614550

open MeasureTheory Filter Set
open scoped Topology ContDiff
open OMA.S_arxiv_2306_14550

/-- The window: equal to one on [-3, 3], zero outside [-4, 4]. -/
noncomputable def hw (y : ℝ) : ℂ := ((min 1 (max 0 (4 - |y|)) : ℝ) : ℂ)

lemma hw_cont : Continuous hw := by
  unfold hw
  exact Complex.continuous_ofReal.comp (by fun_prop)

lemma hw_zero {y : ℝ} (hy : 4 ≤ |y|) : hw y = 0 := by
  unfold hw
  have h1 : max 0 (4 - |y|) = 0 := max_eq_left (by linarith)
  rw [h1, min_eq_right (by norm_num)]
  simp

lemma hw_one {y : ℝ} (hy : |y| ≤ 3) : hw y = 1 := by
  unfold hw
  have h1 : max 0 (4 - |y|) = 4 - |y| := max_eq_right (by linarith)
  rw [h1, min_eq_left (by linarith)]
  simp

lemma hw_supp : HasCompactSupport hw := by
  apply HasCompactSupport.intro (isCompact_Icc (a := (-4 : ℝ)) (b := 4))
  intro y hy
  apply hw_zero
  simp only [Set.mem_Icc, not_and_or, not_le] at hy
  rcases hy with h | h
  · rw [abs_of_neg (by linarith)]; linarith
  · rw [abs_of_pos (by linarith)]; linarith

/-- The focus profile, with value `c0` on (-1, 1). -/
noncomputable def sigFun (c0 : ℝ) : ℝ → ℝ := fun t =>
  if t < -5 then 1 else if t = -5 then 1 else
  if t < -1 then 8 else if t = -1 then 8 else
  if t < 1 then c0 else if t = 1 then 8 else
  if t < 5 then 8 else if t = 5 then 1 else 1

lemma sig_pieces (c0 : ℝ) : Pieces (sigFun c0) :=
  Pieces.cut (-5) 1 (Pieces.continuous continuous_const)
    (Pieces.cut (-1) 8 (Pieces.continuous continuous_const)
      (Pieces.cut 1 8 (Pieces.continuous (continuous_const (y := c0)))
        (Pieces.cut 5 1 (Pieces.continuous (continuous_const (y := (8 : ℝ))))
          (Pieces.continuous (continuous_const (y := (1 : ℝ)))))))

lemma sig_mid (c0 : ℝ) {t : ℝ} (h1 : -1 < t) (h2 : t < 1) : sigFun c0 t = c0 := by
  unfold sigFun
  split_ifs <;> first | rfl | linarith

lemma sig_ge (c0 : ℝ) (hc : 1 ≤ c0) (t : ℝ) : 1 ≤ sigFun c0 t := by
  unfold sigFun
  split_ifs <;> linarith

lemma sig_le (c0 : ℝ) (hc : c0 ≤ 8) (t : ℝ) : sigFun c0 t ≤ 8 := by
  unfold sigFun
  split_ifs <;> linarith

lemma sig_out (c0 : ℝ) {t : ℝ} (h : 1 ≤ |t|) :
    sigFun c0 t = 8 ∨ (sigFun c0 t = 1 ∧ 5 ≤ |t|) := by
  unfold sigFun
  rcases le_or_gt 0 t with ht | ht
  · rw [abs_of_nonneg ht] at h ⊢
    split_ifs <;> first | (left; rfl) | (right; constructor <;> first | rfl | linarith) | linarith
  · rw [abs_of_neg ht] at h ⊢
    split_ifs <;> first | (left; rfl) | (right; constructor <;> first | rfl | linarith) | linarith | (exfalso; exact ‹¬t = -1› (le_antisymm (by linarith) (by linarith))) | (exfalso; exact ‹¬t = 1› (le_antisymm (by linarith) (by linarith)))

lemma sig_atBot (c0 : ℝ) : Tendsto (sigFun c0) atBot (𝓝 1) := by
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_lt_atBot (-5 : ℝ)] with t ht
  unfold sigFun
  rw [if_pos ht]

lemma sig_atTop (c0 : ℝ) : Tendsto (sigFun c0) atTop (𝓝 1) := by
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_gt_atTop (5 : ℝ)] with t ht
  unfold sigFun
  split_ifs <;> first | rfl | linarith

lemma window_far (c0 : ℝ) {t x : ℝ} (ht : 1 ≤ |t|) (hx : |x| < 1 / 2) :
    hw (sigFun c0 t * (x - t)) = 0 := by
  apply hw_zero
  have hd : |t| - |x| ≤ |x - t| := by
    rw [abs_sub_comm]; exact abs_sub_abs_le_abs_sub t x
  rcases sig_out c0 ht with h | ⟨h, h5⟩
  · rw [h, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8)]; nlinarith
  · rw [h, one_mul]; linarith

/-- The bump function on the line. -/
noncomputable def β : ContDiffBump (0 : ℝ) := ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩

noncomputable def bf (x : ℝ) : ℂ := ((β x : ℝ) : ℂ)

lemma bf_cont : ContDiff ℝ ∞ bf :=
  Complex.ofRealCLM.contDiff.comp β.contDiff

lemma bf_supp : HasCompactSupport bf :=
  β.hasCompactSupport.comp_left (g := fun r : ℝ => (r : ℂ)) (by simp)

lemma bf_zero : bf 0 = 1 := by
  unfold bf
  rw [β.one_of_mem_closedBall (by simp [β])]
  simp

lemma bf_small {x : ℝ} (hx : bf x ≠ 0) : |x| < 1 / 2 := by
  have h : x ∈ Function.support β := by
    intro h0; apply hx; unfold bf; rw [h0]; simp
  rw [β.support_eq] at h
  simpa [β, Real.dist_eq] using h

noncomputable def cc : ℂ := (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)

noncomputable def gf (x : ℝ) : ℂ := cc * bf x

lemma bf_memLp : MemLp bf 2 (volume : Measure ℝ) :=
  bf_cont.continuous.memLp_of_hasCompactSupport bf_supp

lemma gf_eq : gf = (fun _ => cc) * bf := by funext x; rfl

lemma gf_supp : HasCompactSupport gf := by rw [gf_eq]; exact bf_supp.mul_left

lemma gf_cont : ContDiff ℝ ∞ gf := by
  unfold gf; exact contDiff_const.mul bf_cont

lemma gf_memLp : MemLp gf 2 (volume : Measure ℝ) :=
  gf_cont.continuous.memLp_of_hasCompactSupport gf_supp

noncomputable def F0 : Signal := bf_memLp.toLp bf

noncomputable def G0 : Signal := gf_memLp.toLp gf

lemma cc_ne_one : cc ≠ 1 := by
  unfold cc
  intro h
  have h2 : ((Real.sqrt 2)⁻¹ : ℝ) = 1 := by exact_mod_cast h
  have h3 : Real.sqrt 2 = 1 := by
    have := inv_eq_one.1 h2
    exact this
  have h4 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  rw [h3] at h4
  norm_num at h4

lemma F0_ne_G0 : F0 ≠ G0 := by
  intro h
  have hae : bf =ᵐ[volume] gf := (MemLp.toLp_eq_toLp_iff bf_memLp gf_memLp).1 h
  have heq : bf = gf :=
    (Continuous.ae_eq_iff_eq volume bf_cont.continuous
      gf_cont.continuous).1 hae
  have h0 := congrFun heq 0
  unfold gf at h0
  rw [bf_zero, mul_one] at h0
  exact cc_ne_one h0.symm

open Classical in
noncomputable def sig : Signal → ℝ → ℝ := fun f => if f = G0 then sigFun 2 else sigFun 1

lemma sig_G0 : sig G0 = sigFun 2 := by
  unfold sig; rw [if_pos rfl]

lemma sig_ne {f : Signal} (h : f ≠ G0) : sig f = sigFun 1 := by
  unfold sig; rw [if_neg h]

lemma sig_cases (f : Signal) : sig f = sigFun 2 ∨ sig f = sigFun 1 := by
  by_cases h : f = G0
  · left; rw [h, sig_G0]
  · right; exact sig_ne h

lemma adm : AdmissibleFocus sig := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro f t
    rcases sig_cases f with h | h <;> rw [h]
    · exact sig_ge 2 (by norm_num) t
    · exact sig_ge 1 le_rfl t
  · intro f a b
    refine ⟨sig f, ?_, fun _ _ => rfl⟩
    rcases sig_cases f with h | h <;> rw [h]
    · exact sig_pieces 2
    · exact sig_pieces 1
  · intro f
    rcases sig_cases f with h | h <;> rw [h]
    · exact ⟨sig_atBot 2, sig_atTop 2⟩
    · exact ⟨sig_atBot 1, sig_atTop 1⟩
  · intro f
    by_cases hf : f = G0
    · subst hf
      refine ⟨fun _ => G0, fun _ => ⟨gf, gf_memLp.coeFn_toLp, gf_supp, gf_cont⟩,
        tendsto_const_nhds, fun ε hε => Eventually.of_forall fun n t => by simpa using hε⟩
    · have hd := Lp.dense_hasCompactSupport_contDiff (F := ℂ) (μ := (volume : Measure ℝ))
        (p := 2) (by norm_num)
      obtain ⟨u, hu, hlim⟩ := mem_closure_iff_seq_limit.1 (hd f)
      refine ⟨u, fun n => ?_, hlim, fun ε hε => ?_⟩
      · obtain ⟨g, h1, h2, h3⟩ := hu n
        exact ⟨g, h1, h2, h3⟩
      · have hev : ∀ᶠ n in atTop, u n ≠ G0 := hlim.eventually (isOpen_ne.mem_nhds hf)
        filter_upwards [hev] with n hn t
        rw [sig_ne hn, sig_ne hf]
        simpa using hε

lemma coeff_eq (γ : ℝ ≃o ℝ) : coefficients γ hw sig F0 = coefficients γ hw sig G0 := by
  have hF : F0 ≠ G0 := F0_ne_G0
  funext t freq
  unfold coefficients
  rw [sig_ne hF, sig_G0]
  apply integral_congr_ae
  have e1 : (F0 : ℝ → ℂ) =ᵐ[volume] bf := bf_memLp.coeFn_toLp
  have e2 : (G0 : ℝ → ℂ) =ᵐ[volume] gf := gf_memLp.coeFn_toLp
  filter_upwards [e1, e2] with x hx1 hx2
  rw [hx1, hx2]
  unfold gf
  by_cases hb : bf x = 0
  · rw [hb]; simp
  have hx := bf_small hb
  by_cases ht : |t| < 1
  · have ht1 : -1 < t := by rw [abs_lt] at ht; linarith
    have ht2 : t < 1 := by rw [abs_lt] at ht; linarith
    rw [sig_mid 1 ht1 ht2, sig_mid 2 ht1 ht2]
    have hd : |x - t| ≤ 3 / 2 := by
      calc |x - t| ≤ |x| + |t| := abs_sub _ _
        _ ≤ 3 / 2 := by linarith
    rw [hw_one (by rw [one_mul]; linarith),
      hw_one (by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; linarith)]
    have hs : Real.sqrt 2 ≠ 0 := by positivity
    unfold cc
    simp only [Real.sqrt_one, Complex.ofReal_one, mul_one, star_mul', Complex.star_def,
      Complex.conj_ofReal]
    push_cast
    field_simp
  · push Not at ht
    rw [window_far 1 ht hx, window_far 2 ht hx]
    simp

end OMA.Aux230614550

open OMA.S_arxiv_2306_14550 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2306_14550.main := by
  intro γ _ _ _
  refine ⟨OMA.Aux230614550.hw, OMA.Aux230614550.sig, OMA.Aux230614550.hw_cont,
    OMA.Aux230614550.hw_supp, OMA.Aux230614550.hw_one (by simp), OMA.Aux230614550.adm,
    fun f t => ?_, fun hinj => OMA.Aux230614550.F0_ne_G0 (hinj (OMA.Aux230614550.coeff_eq γ))⟩
  rcases OMA.Aux230614550.sig_cases f with h | h <;> rw [h]
  · exact OMA.Aux230614550.sig_le 2 (by norm_num) t
  · exact OMA.Aux230614550.sig_le 1 (by norm_num) t
