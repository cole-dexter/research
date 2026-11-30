import OMAStatements.S_oeis_a138350

namespace OMA.Aux138350
open Real

noncomputable def V (m : ℕ) : ℝ := ∫ x in (0:ℝ)..π, Real.cos (2 * x) ^ m

lemma V_eq (m : ℕ) : V m = 2⁻¹ * ∫ x in (0:ℝ)..(2*π), Real.cos x ^ m := by
  unfold V
  have := intervalIntegral.integral_comp_mul_left (fun x => Real.cos x ^ m) (two_ne_zero' ℝ)
    (a := 0) (b := π)
  rw [this]; simp [smul_eq_mul]

lemma V_zero : V 0 = π := by simp [V]

lemma V_one : V 1 = 0 := by rw [V_eq]; simp [integral_cos]

lemma V_ss (m : ℕ) : V (m + 2) = (m + 1) / (m + 2) * V m := by
  rw [V_eq, V_eq, integral_cos_pow]; simp; ring

lemma V_odd (j : ℕ) : V (2 * j + 1) = 0 := by
  induction j with
  | zero => simpa using V_one
  | succ j ih => rw [show 2 * (j + 1) + 1 = (2 * j + 1) + 2 by ring, V_ss, ih, mul_zero]

lemma V_even (j : ℕ) : V (2 * j) = π * (2 * j).factorial / (4 ^ j * (j.factorial : ℝ) ^ 2) := by
  induction j with
  | zero => simp [V_zero]
  | succ j ih =>
    rw [show 2 * (j + 1) = 2 * j + 2 by ring, V_ss, ih, Nat.factorial_succ (2 * j + 1),
      Nat.factorial_succ (2 * j), Nat.factorial_succ j]
    push_cast
    field_simp
    ring

lemma Vdiff (K : ℝ) (n m : ℕ) :
    ∫ x in (0:ℝ)..π, K * (Real.cos (2 * x) ^ n - Real.cos (2 * x) ^ m) = K * (V n - V m) := by
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_sub] <;> try rfl
  all_goals exact Continuous.intervalIntegrable (by fun_prop) _ _

lemma L {F : ℕ → ℝ → ℝ} {G : ℝ → ℝ} (C r : ℝ) (hF : ∀ n, Continuous (F n))
    (hb : ∀ n x, |F n x| ≤ C * (r ^ n / (n.factorial : ℝ)))
    (hl : ∀ x, HasSum (fun n => F n x) (G x)) :
    HasSum (fun n => ∫ x in (0:ℝ)..π, F n x) (∫ x in (0:ℝ)..π, G x) := by
  refine intervalIntegral.hasSum_integral_of_dominated_convergence
    (fun n _ => C * (r ^ n / n.factorial)) (fun n => (hF n).aestronglyMeasurable) ?_ ?_ ?_ ?_
  · intro n; exact Filter.Eventually.of_forall (fun x _ => by rw [Real.norm_eq_abs]; exact hb n x)
  · exact Filter.Eventually.of_forall (fun x _ => (Real.summable_pow_div_factorial r).mul_left C)
  · exact intervalIntegrable_const
  · exact Filter.Eventually.of_forall (fun x _ => hl x)

lemma expS (z c : ℝ) : HasSum (fun n : ℕ => z ^ n / (n.factorial : ℝ) * c) (Real.exp z * c) := by
  have : HasSum (fun n : ℕ => z ^ n / (n.factorial : ℝ)) (Real.exp z) := by
    rw [Real.exp_eq_exp_ℝ]; exact NormedSpace.expSeries_div_hasSum_exp z
  exact this.mul_right c

lemma bnd {y R c K : ℝ} (n : ℕ) (hy : |y| ≤ R) (hc : |c| ≤ K) :
    |y ^ n / (n.factorial : ℝ) * c| ≤ K * (R ^ n / (n.factorial : ℝ)) := by
  rw [abs_mul, abs_div, abs_pow, Nat.abs_cast]
  have hR : 0 ≤ R := (abs_nonneg _).trans hy
  calc |y| ^ n / (n.factorial : ℝ) * |c| ≤ R ^ n / (n.factorial : ℝ) * K := by
        gcongr
    _ = _ := by ring


noncomputable def e (t x : ℝ) : ℝ := Real.exp (t * (2 * Real.cos (2 * x)))
noncomputable def w (x : ℝ) : ℝ := 2 / π * Real.sin x ^ 2
noncomputable def u (x : ℝ) : ℝ := 2 * Real.cos x

lemma w_abs (x : ℝ) : |w x| ≤ 1 := by
  unfold w
  have h1 : 0 ≤ Real.sin x ^ 2 := sq_nonneg _
  have h2 : Real.sin x ^ 2 ≤ 1 := Real.sin_sq_le_one x
  have hp : 2 / π ≤ 1 := by rw [div_le_one Real.pi_pos]; linarith [Real.pi_gt_three]
  have hp0 : 0 ≤ 2 / π := by positivity
  rw [abs_of_nonneg (by positivity)]
  nlinarith

lemma c2_abs (t x : ℝ) : |t * (2 * Real.cos (2 * x))| ≤ 2 * |t| := by
  rw [abs_mul, abs_mul]
  have := Real.abs_cos_le_one (2 * x)
  have h2 : |(2:ℝ)| = 2 := by norm_num
  rw [h2]; nlinarith [abs_nonneg t]

lemma w_eq (x : ℝ) : w x = 1 / π * (1 - Real.cos (2 * x)) := by
  unfold w; rw [Real.cos_two_mul, Real.sin_sq]; ring

lemma uw_eq (x : ℝ) : u x ^ 2 * w x = 2 / π * (1 - Real.cos (2 * x) ^ 2) := by
  unfold w u; rw [Real.cos_two_mul, Real.sin_sq]; ring

noncomputable def J0 (t : ℝ) : ℝ := ∫ x in (0:ℝ)..π, e t x * w x
noncomputable def J1 (t : ℝ) : ℝ := ∫ x in (0:ℝ)..π, e t x * u x * w x
noncomputable def J2 (t : ℝ) : ℝ := ∫ x in (0:ℝ)..π, e t x * u x ^ 2 * w x

lemma J0_series (t : ℝ) : HasSum (fun n : ℕ => (2 * t) ^ n / (n.factorial : ℝ) *
    (1 / π * (V n - V (n + 1)))) (J0 t) := by
  have := L (F := fun n x => (t * (2 * Real.cos (2 * x))) ^ n / (n.factorial : ℝ) * w x)
    (G := fun x => e t x * w x) 1 (2 * |t|) (fun n => by unfold w; fun_prop)
    (fun n x => bnd n (c2_abs t x) (w_abs x)) (fun x => expS _ _)
  convert this using 1
  · funext n
    rw [← Vdiff, ← intervalIntegral.integral_const_mul]
    congr 1; funext x
    rw [w_eq]; ring
  · rfl

lemma J2_series (t : ℝ) : HasSum (fun n : ℕ => (2 * t) ^ n / (n.factorial : ℝ) *
    (2 / π * (V n - V (n + 2)))) (J2 t) := by
  have hb : ∀ x, |u x ^ 2 * w x| ≤ 4 := by
    intro x; rw [uw_eq]
    have h1 : 0 ≤ Real.cos (2 * x) ^ 2 := sq_nonneg _
    have h2 : Real.cos (2 * x) ^ 2 ≤ 1 := Real.cos_sq_le_one _
    have hp : 2 / π ≤ 1 := by rw [div_le_one Real.pi_pos]; linarith [Real.pi_gt_three]
    have hp0 : 0 ≤ 2 / π := by positivity
    rw [abs_of_nonneg (by nlinarith)]
    nlinarith
  have := L (F := fun n x => (t * (2 * Real.cos (2 * x))) ^ n / (n.factorial : ℝ) * (u x ^ 2 * w x))
    (G := fun x => e t x * (u x ^ 2 * w x)) 4 (2 * |t|) (fun n => by unfold w u; fun_prop)
    (fun n x => bnd n (c2_abs t x) (hb x)) (fun x => expS _ _)
  convert this using 1
  · funext n
    rw [← Vdiff, ← intervalIntegral.integral_const_mul]
    congr 1; funext x
    rw [uw_eq]; ring
  · unfold J2; congr 1; funext x; ring

lemma J1_zero (t : ℝ) : J1 t = 0 := by
  have h := intervalIntegral.integral_comp_sub_left (fun x => e t x * u x * w x) π (a := 0) (b := π)
  simp only [sub_self, sub_zero] at h
  have h2 : (fun x => e t (π - x) * u (π - x) * w (π - x)) = fun x => -(e t x * u x * w x) := by
    funext x
    simp only [e, u, w, Real.cos_pi_sub, Real.sin_pi_sub]
    rw [show 2 * (π - x) = 2 * π - 2 * x by ring, Real.cos_two_pi_sub]
    ring
  rw [h2, intervalIntegral.integral_neg] at h
  unfold J1
  linarith


open OMA.S_oeis_a138350

lemma sumA (s : ℝ) (hs : 0 ≤ s) : Summable (fun k : ℕ => s ^ k / ((k.factorial : ℝ) ^ 2)) := by
  refine Summable.of_nonneg_of_le (fun k => by positivity) (fun k => ?_)
    (Real.summable_pow_div_factorial s)
  have h1 : (1 : ℝ) ≤ k.factorial := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero k)
  apply div_le_div_of_nonneg_left (by positivity) (by positivity)
  nlinarith

lemma sumB (s : ℝ) (hs : 0 ≤ s) :
    Summable (fun k : ℕ => s ^ k / ((k.factorial : ℝ) * ((k + 1).factorial : ℝ))) := by
  refine Summable.of_nonneg_of_le (fun k => by positivity) (fun k => ?_)
    (Real.summable_pow_div_factorial s)
  have h1 : (1 : ℝ) ≤ (k + 1).factorial := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero _)
  have h0 : (0 : ℝ) < k.factorial := by exact_mod_cast Nat.factorial_pos k
  apply div_le_div_of_nonneg_left (by positivity) (by positivity)
  nlinarith

lemma hI0 (t : ℝ) : HasSum (fun k : ℕ => (2 * t / 2) ^ (2 * k) / ((k.factorial : ℝ) ^ 2))
    (I0 (2 * t)) := by
  apply Summable.hasSum
  refine (sumA (t ^ 2) (sq_nonneg t)).congr (fun k => ?_)
  rw [show 2 * t / 2 = t by ring, pow_mul]

lemma hI1 (t : ℝ) : HasSum (fun k : ℕ => (2 * t / 2) ^ (2 * k + 1) /
    ((k.factorial : ℝ) * ((k + 1).factorial : ℝ))) (I1 (2 * t)) := by
  apply Summable.hasSum
  refine ((sumB (t ^ 2) (sq_nonneg t)).mul_left t).congr (fun k => ?_)
  rw [show 2 * t / 2 = t by ring, pow_succ t (2 * k), pow_mul]; ring

lemma four_pow (k : ℕ) : (4 : ℝ) ^ k = 2 ^ (2 * k) := by rw [pow_mul]; norm_num

lemma S0 (t : ℝ) : HasSum (fun n : ℕ => (2 * t) ^ n / (n.factorial : ℝ) *
    (1 / π * (V n - V (n + 1)))) (I0 (2 * t) - I1 (2 * t)) := by
  have hE : HasSum (fun k : ℕ => (2 * t) ^ (2 * k) / ((2 * k).factorial : ℝ) *
      (1 / π * (V (2 * k) - V (2 * k + 1)))) (I0 (2 * t)) := by
    refine (hI0 t).congr_fun ?_
    intro k
    rw [V_even, V_odd, four_pow, show 2 * t / 2 = t by ring]
    have := Real.pi_pos.ne'
    have h0 : ((2 * k).factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
    have h1 : (k.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
    rw [mul_pow]
    field_simp
    ring
  have hO : HasSum (fun k : ℕ => (2 * t) ^ (2 * k + 1) / ((2 * k + 1).factorial : ℝ) *
      (1 / π * (V (2 * k + 1) - V (2 * k + 1 + 1)))) (-I1 (2 * t)) := by
    refine ((hI1 t).neg).congr_fun ?_
    intro k
    rw [show 2 * k + 1 + 1 = 2 * (k + 1) by ring, V_even, V_odd, four_pow,
      show 2 * t / 2 = t by ring, Nat.factorial_succ (k), show 2 * (k + 1) = (2 * k + 1) + 1 by ring,
      Nat.factorial_succ (2 * k + 1)]
    have := Real.pi_pos.ne'
    have h0 : ((2 * k + 1).factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
    have h1 : (k.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
    push_cast
    rw [mul_pow]
    field_simp
    ring
  have := HasSum.even_add_odd (f := fun n : ℕ => (2 * t) ^ n / (n.factorial : ℝ) *
    (1 / π * (V n - V (n + 1)))) hE hO
  rwa [← sub_eq_add_neg] at this

lemma S2 (t : ℝ) (ht : t ≠ 0) : HasSum (fun n : ℕ => (2 * t) ^ n / (n.factorial : ℝ) *
    (2 / π * (V n - V (n + 2)))) (I1 (2 * t) / t) := by
  have hE : HasSum (fun k : ℕ => (2 * t) ^ (2 * k) / ((2 * k).factorial : ℝ) *
      (2 / π * (V (2 * k) - V (2 * k + 2)))) (I1 (2 * t) / t) := by
    refine ((hI1 t).div_const t).congr_fun ?_
    intro k
    rw [show 2 * k + 2 = 2 * (k + 1) by ring, V_even, V_even, four_pow, four_pow,
      show 2 * t / 2 = t by ring, Nat.factorial_succ (k), show 2 * (k + 1) = (2 * k + 1) + 1 by ring,
      Nat.factorial_succ (2 * k + 1), Nat.factorial_succ (2 * k)]
    have := Real.pi_pos.ne'
    have h0 : ((2 * k).factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
    have h1 : (k.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
    push_cast
    rw [mul_pow]
    field_simp
    ring
  have hO : HasSum (fun k : ℕ => (2 * t) ^ (2 * k + 1) / ((2 * k + 1).factorial : ℝ) *
      (2 / π * (V (2 * k + 1) - V (2 * k + 1 + 2)))) 0 := by
    refine (hasSum_zero).congr_fun ?_
    intro k
    rw [show 2 * k + 1 + 2 = 2 * (k + 1) + 1 by ring, V_odd, V_odd]; simp
  have := HasSum.even_add_odd (f := fun n : ℕ => (2 * t) ^ n / (n.factorial : ℝ) *
    (2 / π * (V n - V (n + 2)))) hE hO
  rwa [add_zero] at this


noncomputable def g (x y : ℝ) : ℝ := 2 * Real.cos (2 * x) + 2 * Real.cos (2 * y)
noncomputable def h (x y : ℝ) : ℝ :=
  (2 * Real.cos x - 2 * Real.cos y) ^ 2 * (2 / π * Real.sin x ^ 2) * (2 / π * Real.sin y ^ 2)
noncomputable def E (t : ℝ) : ℝ := ∫ x in (0:ℝ)..π, ∫ y in (0:ℝ)..π, Real.exp (t * g x y) * h x y

lemma inner (t x : ℝ) : ∫ y in (0:ℝ)..π, Real.exp (t * g x y) * h x y =
    (e t x * u x ^ 2 * w x) * J0 t - 2 * (e t x * u x * w x) * J1 t + (e t x * w x) * J2 t := by
  have hfun : (fun y => Real.exp (t * g x y) * h x y) = fun y =>
      (e t x * u x ^ 2 * w x) * (e t y * w y) - 2 * (e t x * u x * w x) * (e t y * u y * w y) +
        (e t x * w x) * (e t y * u y ^ 2 * w y) := by
    funext y
    simp only [g, h, e, u, w]
    rw [mul_add t, Real.exp_add]; ring
  rw [hfun, intervalIntegral.integral_add, intervalIntegral.integral_sub,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul]
  · rfl
  all_goals exact Continuous.intervalIntegrable (by unfold e u w; fun_prop) _ _

lemma Efac (t : ℝ) : E t = 2 * J0 t * J2 t := by
  unfold E
  simp_rw [inner]
  rw [intervalIntegral.integral_add, intervalIntegral.integral_sub,
    intervalIntegral.integral_mul_const, intervalIntegral.integral_mul_const,
    intervalIntegral.integral_mul_const]
  · rw [J1_zero]
    change J2 t * J0 t - (∫ x in (0:ℝ)..π, 2 * (e t x * u x * w x)) * 0 + J0 t * J2 t = _
    ring
  all_goals first
    | exact Continuous.intervalIntegrable (by unfold e u w; fun_prop) _ _
    | exact Continuous.intervalIntegrable (by unfold e w; fun_prop) _ _

lemma g_abs (t x y : ℝ) : |t * g x y| ≤ 4 * |t| := by
  rw [abs_mul]
  have h1 := Real.abs_cos_le_one (2 * x)
  have h2 := Real.abs_cos_le_one (2 * y)
  have : |g x y| ≤ 4 := by
    unfold g
    calc |2 * Real.cos (2 * x) + 2 * Real.cos (2 * y)|
        ≤ |2 * Real.cos (2 * x)| + |2 * Real.cos (2 * y)| := abs_add_le _ _
      _ ≤ 4 := by rw [abs_mul, abs_mul]; norm_num; linarith
  nlinarith [abs_nonneg t]

lemma h_abs (x y : ℝ) : |h x y| ≤ 16 := by
  unfold h
  have hx := w_abs x
  have hy := w_abs y
  unfold w at hx hy
  have c1 := Real.neg_one_le_cos x
  have c2 := Real.cos_le_one x
  have c3 := Real.neg_one_le_cos y
  have c4 := Real.cos_le_one y
  have hA : |(2 * Real.cos x - 2 * Real.cos y) ^ 2| ≤ 16 := by
    rw [abs_of_nonneg (sq_nonneg _)]; nlinarith
  rw [abs_mul, abs_mul]
  calc |(2 * Real.cos x - 2 * Real.cos y) ^ 2| * |2 / π * Real.sin x ^ 2| * |2 / π * Real.sin y ^ 2|
      ≤ 16 * 1 * 1 := by gcongr
    _ = 16 := by norm_num

lemma Eseries (t : ℝ) : HasSum (fun n : ℕ => ∫ x in (0:ℝ)..π, ∫ y in (0:ℝ)..π,
    (t * g x y) ^ n / (n.factorial : ℝ) * h x y) (E t) := by
  apply L (16 * π) (4 * |t|)
  · intro n
    exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (by unfold g h; fun_prop) 0 π
  · intro n x
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := π)
      (C := 16 * ((4 * |t|) ^ n / (n.factorial : ℝ)))
      (f := fun y => (t * g x y) ^ n / (n.factorial : ℝ) * h x y)
      (fun y _ => by rw [Real.norm_eq_abs]; exact bnd n (g_abs t x y) (h_abs x y))
    rw [Real.norm_eq_abs, sub_zero, abs_of_pos Real.pi_pos] at this
    linarith
  · intro x
    exact L 16 (4 * |t|) (fun n => by unfold g h; fun_prop)
      (fun n y => bnd n (g_abs t x y) (h_abs x y)) (fun y => expS _ _)

end OMA.Aux138350

open OMA.S_oeis_a138350 in
theorem OMA.solution : type_of% @OMA.S_oeis_a138350.main := by
  intro t ht
  have hJ0 : OMA.Aux138350.J0 t = I0 (2 * t) - I1 (2 * t) :=
    (OMA.Aux138350.J0_series t).unique (OMA.Aux138350.S0 t)
  have hJ2 : OMA.Aux138350.J2 t = I1 (2 * t) / t :=
    (OMA.Aux138350.J2_series t).unique (OMA.Aux138350.S2 t ht)
  have hE := (OMA.Aux138350.Eseries t).mul_left (1 / 2)
  have key : (fun n : ℕ => a n * t ^ n / (n.factorial : ℝ)) = fun n : ℕ => 1 / 2 *
      ∫ x in (0:ℝ)..Real.pi, ∫ y in (0:ℝ)..Real.pi,
        (t * OMA.Aux138350.g x y) ^ n / (n.factorial : ℝ) * OMA.Aux138350.h x y := by
    funext n
    unfold a
    rw [show ∀ I : ℝ, 1 / 2 * I * t ^ n / (n.factorial : ℝ) = 1 / 2 * (I * (t ^ n / n.factorial))
      from fun I => by ring]
    congr 1
    rw [← intervalIntegral.integral_mul_const]
    congr 1; funext x
    rw [← intervalIntegral.integral_mul_const]
    congr 1; funext y
    simp only [OMA.Aux138350.g, OMA.Aux138350.h]
    rw [mul_pow]
    ring
  have hval : I1 (2 * t) * (I0 (2 * t) - I1 (2 * t)) / t = 1 / 2 * OMA.Aux138350.E t := by
    rw [OMA.Aux138350.Efac, hJ0, hJ2]; field_simp
  rw [key, hval]
  exact hE
