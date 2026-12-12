import OMAStatements.S_mo_181861

-- Cole Dexter (@cole-dexter) and GPT-6 via Codex

namespace OMA.S_mo_181861
open ModularForm
noncomputable section

private def residueEquiv : Fin 5 × ℕ ≃ ℕ where
  toFun p := 5 * p.2 + p.1.val
  invFun n := (⟨n % 5, by omega⟩, n / 5)
  left_inv := by
    rintro ⟨a, n⟩
    ext <;> dsimp <;> omega
  right_inv n := by dsimp; omega

lemma regroup (q : ℂ) (h : ‖q‖ < 1) :
    P q 1 * P q 4 * (P q 2 * P q 3) * euler (q ^ 5) = euler q ∧ euler q ≠ 0 := by
  have hs := summable_geometric_of_lt_one (norm_nonneg q) h
  constructor
  · have hm : Multipliable (fun p : Fin 5 × ℕ ↦ 1 - q ^ (residueEquiv p + 1)) :=
      residueEquiv.multipliable_iff.mpr (ModularForm.multipliable_one_sub_pow h)
    have hf : ∀ a : Fin 5, Multipliable (fun n : ℕ ↦ 1 - q ^ (residueEquiv (a, n) + 1)) := by
      intro a
      apply multipliable_one_add_of_summable (f := fun n ↦ -q ^ (residueEquiv (a, n) + 1))
      have hi : Function.Injective (fun n ↦ residueEquiv (a, n) + 1) := by
        intro n m heq
        exact congrArg Prod.snd (residueEquiv.injective (Nat.add_right_cancel heq))
      simpa [Function.comp_def] using hs.comp_injective hi
    have h5 : euler (q ^ 5) = P q 5 := by
      unfold euler P
      simp_rw [← pow_mul, Nat.mul_add]
    rw [h5, euler, ← residueEquiv.tprod_eq (fun n : ℕ ↦ 1 - q ^ (n + 1)), hm.tprod_prod' hf,
      tprod_fintype]
    simp only [residueEquiv, Equiv.coe_fn_mk, Nat.add_assoc]
    change _ = ∏ a : Fin 5, P q (a.val + 1)
    norm_num [Fin.prod_univ_succ]
    ring
  · unfold euler
    refine tprod_one_add_ne_zero_of_summable (f := fun n ↦ -q ^ (n + 1)) ?_ ?_
    · intro n
      rw [← sub_eq_add_neg, sub_ne_zero]
      intro heq
      have hl : ‖q ^ (n + 1)‖ < 1 := by
        rw [norm_pow]
        exact pow_lt_one₀ (norm_nonneg _) h (by omega)
      simp [← heq] at hl
    · simpa using (summable_nat_add_iff 1).mpr hs


open UpperHalfPlane
private lemma inv_k_Spos {z : ℂ} (hz : 0 < z.im) : 0 < (-1/z).im := by
  have h0 : z ≠ 0 := by intro h; simp [h] at hz
  simpa [Complex.div_im, neg_div] using div_pos hz (Complex.normSq_pos.mpr h0)

private lemma inv_k_sqrt4 {z : ℂ} (hz : z ≠ 0) : Complex.sqrt z ^ 4 = z ^ 2 := by
  have h : Complex.sqrt z ^ 2 = z := by
    rw [sqrt_eq_exp hz, sq, ← Complex.exp_add, add_halves, Complex.exp_log hz]
  rw [show 4 = 2 * 2 by rfl, pow_mul, h]

private lemma inv_k_S {z : ℂ} (hz : 0 < z.im) :
    eta (-1/z)^4 = - z^2 * eta z^4 := by
  have h0 : z ≠ 0 := by intro h; simp [h] at hz
  have he : eta (-1/z) = (Complex.sqrt Complex.I)⁻¹ * (Complex.sqrt z * eta z) :=
    eta_comp_eq_csqrt_I_inv (show z ∈ upperHalfPlaneSet from hz)
  rw [he, mul_pow, inv_pow, inv_k_sqrt4 Complex.I_ne_zero, Complex.I_sq,
    mul_pow, inv_k_sqrt4 h0]
  simp

private lemma inv_k_T (z : ℂ) (m : ℕ) :
    eta (z - (m : ℂ))^4 =
      Complex.exp ((m : ℂ) * (-(Real.pi : ℂ) * Complex.I / 3)) * eta z^4 := by
  have hq : Function.Periodic.qParam 1 (z - (m : ℂ)) = Function.Periodic.qParam 1 z := by
    simp only [Function.Periodic.qParam, Complex.ofReal_one, div_one, mul_sub,
      Complex.exp_sub, mul_comm _ (m : ℂ), Complex.exp_nat_mul_two_pi_mul_I]
  unfold eta eta_q
  rw [hq, mul_pow, mul_pow, ← mul_assoc]
  congr 1
  simp only [Function.Periodic.qParam, ← Complex.exp_nat_mul, ← Complex.exp_add]
  congr 1
  push_cast
  ring

private lemma inv_k_eta4 (z : ℂ) (hz : 0 < z.im) (m : ℕ) :
    1 + (m : ℂ) * z ≠ 0 ∧ 0 < (z / (1 + (m : ℂ) * z)).im ∧
      eta (z / (1 + (m : ℂ) * z))^4 = (1 + (m : ℂ) * z)^2 *
        Complex.exp ((m : ℂ) * (-(Real.pi : ℂ) * Complex.I / 3)) * eta z^4 := by
  have h0 : z ≠ 0 := by intro h; simp [h] at hz
  have hw : 0 < (-1/z - (m : ℂ)).im := by simpa using inv_k_Spos hz
  have hw0 : -1/z - (m : ℂ) ≠ 0 := by intro h; rw [h] at hw; simp at hw
  have hwz : (-1/z - (m : ℂ)) * z = -(1 + (m : ℂ) * z) := by field_simp; ring
  have hd : 1 + (m : ℂ) * z ≠ 0 := by
    intro h
    exact mul_ne_zero hw0 h0 (by rw [hwz, h, neg_zero])
  have he : z / (1 + (m : ℂ) * z) = -1 / (-1/z - (m : ℂ)) := by
    rw [div_eq_div_iff hd hw0, mul_comm z, hwz, neg_one_mul]
  rw [he, inv_k_S hw, inv_k_T, inv_k_S hz]
  refine ⟨hd, inv_k_Spos hw, ?_⟩
  rw [show 1 + (m : ℂ) * z = -((-1/z - (m : ℂ)) * z) by rw [hwz, neg_neg]]
  ring

private lemma inv_k_phase (a n : ℕ) :
    Complex.exp (((a*n : ℕ) : ℂ) * (-(Real.pi : ℂ) * Complex.I / 3)) =
      Complex.exp ((n : ℂ) * (-(Real.pi : ℂ) * Complex.I / 3)) ^ a := by
  rw [Nat.cast_mul, mul_assoc, Complex.exp_nat_mul]

lemma inv_k (τ : ℂ) (hτ : 0 < τ.im) (n : ℕ) :
    0 < (τ / (1 + 4 * (n:ℂ) * τ)).im ∧ k (τ / (1 + 4 * (n:ℂ) * τ)) = k τ := by
  have hhalf : 0 < (τ/2).im := by simpa using hτ
  have hdoub : 0 < (2*τ).im := by simpa [Complex.mul_im] using hτ
  obtain ⟨hd,hpos,e⟩ := inv_k_eta4 τ hτ (4*n)
  have eh := (inv_k_eta4 (τ/2) hhalf (8*n)).2.2
  have ed := (inv_k_eta4 (2*τ) hdoub (2*n)).2.2
  rw [inv_k_phase] at e eh ed
  push_cast at hd hpos e eh ed
  have hh : τ / (1 + 4 * (n:ℂ) * τ) / 2 = (τ/2) / (1 + 4 * (n:ℂ) * τ) := by ring
  have hw : 2 * (τ / (1 + 4 * (n:ℂ) * τ)) = 2 * τ / (1 + 4 * (n:ℂ) * τ) := by ring
  rw [show 8 * (n:ℂ) * (τ/2) = 4 * (n:ℂ) * τ by ring] at eh
  rw [show 2 * (n:ℂ) * (2*τ) = 4 * (n:ℂ) * τ by ring] at ed
  refine ⟨hpos, ?_⟩
  have he := eta_ne_zero (show τ ∈ upperHalfPlaneSet from hτ)
  have hp := Complex.exp_ne_zero ((n : ℂ) * (-(Real.pi : ℂ) * Complex.I / 3))
  unfold k
  rw [hh, hw, show 8 = 4 * 2 by rfl, pow_mul, ed, show 12 = 4 * 3 by rfl, pow_mul, e, eh]
  field_simp
  ring


open Filter Topology

lemma nome_infinite (τ : ℂ) (hτ : 0 < τ.im) (b : ℤ) (hb : b ≠ 0) :
    ¬ (Set.range fun n : ℕ => Complex.exp (b * (Real.pi * Complex.I *
      (τ / (1 + 4 * (n : ℂ) * τ)) / 60))).Finite := by
  have hτ0 : τ ≠ 0 := fun e => by simp [e] at hτ
  let z := fun n : ℕ => τ / (1 + 4 * (n : ℂ) * τ)
  let f := fun n : ℕ => Complex.exp (b * (Real.pi * Complex.I * z n / 60))
  have hlim : Tendsto z atTop (𝓝 0) := by
    have hi : Tendsto (fun n : ℕ => (n : ℂ)⁻¹) atTop (𝓝 0) :=
      tendsto_inv₀_cobounded.comp tendsto_natCast_atTop_cobounded
    have ht := (hi.mul_const τ).div (hi.add_const (4 * τ)) (by simp [hτ0])
    simp only [zero_mul, zero_add, zero_div] at ht
    refine ht.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hn0 : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
    dsimp [z]
    rw [← mul_div_mul_left τ (1 + 4 * (n : ℂ) * τ) (inv_ne_zero hn0)]
    congr 1
    field_simp
  have hf : Tendsto f atTop (𝓝 1) := by
    simpa [f, Function.comp_def] using Complex.continuous_exp.continuousAt.tendsto.comp
      (((hlim.const_mul (Real.pi * Complex.I)).div_const 60).const_mul (b : ℂ))
  have hne (n : ℕ) : f n ≠ 1 := by
    have hd : 1 + 4 * (n : ℂ) * τ ≠ 0 := by
      by_cases hn : n = 0
      · simp [hn]
      have hm : 0 < (1 + 4 * (n : ℂ) * τ).im := by
        simp [Complex.mul_im, Complex.mul_re]
        positivity
      intro e
      simp [e] at hm
    have hz : (z n).im ≠ 0 := by
      have he : (z n).im = τ.im / Complex.normSq (1 + 4 * (n : ℂ) * τ) := by
        dsimp [z]
        rw [Complex.div_im]
        simp [Complex.mul_re, Complex.mul_im]
        ring
      rw [he]
      exact div_ne_zero hτ.ne' (Complex.normSq_pos.mpr hd).ne'
    intro e
    obtain ⟨m, hm⟩ := Complex.exp_eq_one_iff.mp e
    have hr := congrArg Complex.re hm
    simp [Complex.mul_re, Complex.mul_im,
      Real.pi_ne_zero, hb, hz] at hr
  intro hfin
  have hs : IsClosed (Set.range f \ {1}) := hfin.sdiff.isClosed
  have hw := hs.mem_of_tendsto hf (Eventually.of_forall fun n =>
    ⟨Set.mem_range_self n, hne n⟩)
  exact hw.2 rfl



lemma sextic (r t j : ℂ) (hr : r ^ 5 * (t + 11 + r ^ 5) = 1)
    (hj : j * (r ^ 5 * (1 - 11 * r ^ 5 - r ^ 10) ^ 5) =
      (1 + 228 * r ^ 5 + 494 * r ^ 10 - 228 * r ^ 15 + r ^ 20) ^ 3) :
    (t ^ 2 + 250 * t + 3125) ^ 3 = j * t ^ 5 := by
  have hr0 : r ≠ 0 := fun e => by simp [e] at hr
  have h : r ^ 5 * t = 1 - 11 * r ^ 5 - r ^ 10 := by
    linear_combination hr
  have hc : r ^ 10 * (t ^ 2 + 250 * t + 3125) =
      1 + 228 * r ^ 5 + 494 * r ^ 10 - 228 * r ^ 15 + r ^ 20 := by
    calc
      _ = (r ^ 5 * t) ^ 2 + 250 * r ^ 5 * (r ^ 5 * t) + 3125 * r ^ 10 := by ring
      _ = _ := by rw [h]; ring
  rw [← h, ← hc] at hj
  apply mul_left_cancel₀ (pow_ne_zero 30 hr0)
  rw [mul_pow (r ^ 10), ← pow_mul] at hj
  rw [← hj]
  ring


open Polynomial

/-- Fixing the invariant leaves at most six parameters, ten ratios per
parameter and twelve scales per ratio. Distinct branches can coincide. -/
lemma fiber_bound (j : ℂ) :
    ∃ s : Finset (ℂ × ℂ), s.card ≤ 720 ∧ ∀ t r a : ℂ,
      (t^2+250*t+3125)^3 = j*t^5 →
      r^10 + (t+11)*r^5 = 1 →
      a^12 * (t*r^6) = 1 → (a, r*a) ∈ s := by
  classical
  let P : ℂ[X] := (X^2 + C 250 * X + C 3125)^3 - C j * X^5
  let Q (t : ℂ) : ℂ[X] := X^10 + C (t+11) * X^5 - 1
  let R (t r : ℂ) : ℂ[X] := X^12 * C (t*r^6) - 1
  let pts (p : ℂ[X]) := p.roots.toFinset
  have size (p : ℂ[X]) : (pts p).card ≤ p.natDegree :=
    p.roots.toFinset_card_le.trans (card_roots' p)
  have root (p : ℂ[X]) (x : ℂ) (h0 : p.eval 0 ≠ 0) (hx : p.eval x = 0) :
      x ∈ pts p := by
    have hp : p ≠ 0 := fun e => h0 (by rw [e, eval_zero])
    exact Multiset.mem_toFinset.mpr ((mem_roots hp).mpr hx)
  have degP : P.natDegree ≤ 6 := by
    unfold P
    compute_degree
  have degQ (t : ℂ) : (Q t).natDegree ≤ 10 := by
    unfold Q
    compute_degree
  have degR (t r : ℂ) : (R t r).natDegree ≤ 12 := by
    unfold R
    compute_degree
  let branches (t r : ℂ) := (pts (R t r)).image (fun a => (a, r*a))
  let fibers (t : ℂ) := (pts (Q t)).biUnion (branches t)
  refine ⟨(pts P).biUnion fibers, ?_, ?_⟩
  · have bound (t : ℂ) : (fibers t).card ≤ 120 := by
      refine (Finset.card_biUnion_le_card_mul _ _ 12 ?_).trans
        (Nat.mul_le_mul_right 12 ((size _).trans (degQ t)))
      intro r _
      exact Finset.card_image_le.trans ((size _).trans (degR t r))
    exact (Finset.card_biUnion_le_card_mul _ _ 120 (fun t _ => bound t)).trans
      (Nat.mul_le_mul_right 120 ((size _).trans degP))
  · intro t r a ht hr ha
    refine Finset.mem_biUnion.mpr ⟨t, root P t ?_ ?_, ?_⟩
    · norm_num [P]
    · simp only [P, eval_sub, eval_mul, eval_add, eval_pow, eval_X, eval_C]
      exact sub_eq_zero.mpr ht
    refine Finset.mem_biUnion.mpr ⟨r, root (Q t) r ?_ ?_, ?_⟩
    · norm_num [Q]
    · simp only [Q, eval_sub, eval_mul, eval_add, eval_pow, eval_X, eval_C, eval_one]
      exact sub_eq_zero.mpr hr
    refine Finset.mem_image.mpr ⟨a, root (R t r) a ?_ ?_, rfl⟩
    · norm_num [R]
    · simp only [R, eval_sub, eval_mul, eval_pow, eval_X, eval_C, eval_one]
      exact sub_eq_zero.mpr ha


private lemma scale (τ : ℂ) (hτ : 0 < τ.im) :
    A τ ^ 12 * (T τ * R τ ^ 6) = 1 ∧ B τ = R τ * A τ ∧
    G τ ≠ 0 ∧ H τ ≠ 0 := by
  have hq : ‖q τ‖ < 1 := by
    rw [q, Complex.norm_exp, Real.exp_lt_one_iff]
    simp [Complex.mul_re, Complex.mul_im]
    exact mul_pos Real.pi_pos hτ
  have hu : u τ ≠ 0 := Complex.exp_ne_zero _
  have huq : u τ ^ 60 = q τ := by
    unfold u q
    rw [← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  obtain ⟨hp,hn⟩ := regroup _ hq
  rw [← hp] at hn
  obtain ⟨hw,h5⟩ := mul_ne_zero_iff.mp hn
  obtain ⟨hg,hh⟩ := mul_ne_zero_iff.mp hw
  have hG : G τ ≠ 0 := inv_ne_zero hg
  have hH : H τ ≠ 0 := inv_ne_zero hh
  refine ⟨?_, ?_, hG, hH⟩
  · have ht : T τ = ((P (q τ) 1 * P (q τ) 4) * (P (q τ) 2 * P (q τ) 3))^6 /
        u τ ^ 60 := by
      rw [T, ← hp, mul_div_cancel_right₀ _ h5, huq]
    rw [ht]
    unfold A R G H
    obtain ⟨g₁,g₄⟩ := mul_ne_zero_iff.mp hg
    obtain ⟨h₂,h₃⟩ := mul_ne_zero_iff.mp hh
    field_simp
  · unfold B R A
    field_simp


end
end OMA.S_mo_181861

open OMA.S_mo_181861

theorem OMA.solution : type_of% @OMA.S_mo_181861.main := by
  intro ht hj
  have eqs : ∀ τ : ℂ, 0 < τ.im → equations (k τ) (T τ) (R τ) (A τ) (B τ) := by
    intro τ hτ
    obtain ⟨a,b,_⟩ := scale τ hτ
    refine ⟨sextic _ _ _ (ht τ hτ) (hj τ hτ), ?_, a, b⟩
    linear_combination ht τ hτ
  have card : ∀ x : ℂ, ∃ s : Finset (ℂ × ℂ), s.card ≤ 720 ∧
      ∀ t r a b : ℂ, equations x t r a b → (a,b) ∈ s := by
    intro x
    obtain ⟨s, hs, hmem⟩ := fiber_bound (J x)
    refine ⟨s, hs, ?_⟩
    rintro t r a b ⟨h1,h2,h3,rfl⟩
    exact hmem t r a h1 h2 h3
  refine ⟨eqs, card, ?_⟩
  intro τ hτ
  obtain ⟨s, _, hmem⟩ := card (k τ)
  let z (n : ℕ) := τ / (1 + 4 * (n : ℂ) * τ)
  have hz (n : ℕ) : z n ∈ atModulus (k τ) := inv_k τ hτ n
  have hs (n : ℕ) : (A (z n), B (z n)) ∈ s := by
    apply hmem (T (z n)) (R (z n))
    rw [← (hz n).2]
    exact eqs _ (hz n).1
  constructor
  · intro hfin
    apply nome_infinite τ hτ 1 (by decide)
    apply ((hfin.prod s.finite_toSet).image
      (fun w : ℂ × ℂ × ℂ => w.1 / w.2.1)).subset
    rintro _ ⟨n,rfl⟩
    refine ⟨(G (z n),A (z n),B (z n)), ⟨⟨z n,hz n,rfl⟩,hs n⟩, ?_⟩
    have hG := (scale _ (hz n).1).2.2.1
    simp only [Int.cast_one, one_mul]
    change G (z n) / A (z n) = u (z n)
    rw [A, div_div_eq_mul_div, mul_div_cancel_left₀ _ hG]
  · intro hfin
    apply nome_infinite τ hτ 11 (by decide)
    apply ((hfin.prod s.finite_toSet).image
      (fun w : ℂ × ℂ × ℂ => w.2.2 / w.1)).subset
    rintro _ ⟨n,rfl⟩
    refine ⟨(H (z n),A (z n),B (z n)), ⟨⟨z n,hz n,rfl⟩,hs n⟩, ?_⟩
    have hH := (scale _ (hz n).1).2.2.2
    change B (z n) / H (z n) = Complex.exp ((11 : ℤ) * (Real.pi * Complex.I * z n / 60))
    rw [B, mul_div_cancel_right₀ _ hH, u, ← Complex.exp_nat_mul]
    norm_num
