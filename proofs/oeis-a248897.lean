import OMAStatements.S_oeis_a248897

open Real Complex

namespace Aux248897

lemma cot_hasSum_real (x : ℝ) (hx : (x : ℂ) ∈ Complex.integerComplement) :
    HasSum (fun n : ℕ => 1 / (x - (n + 1)) + 1 / (x + (n + 1)))
      (π * Real.cot (π * x) - 1 / x) := by
  have h := (summable_cotTerm hx).hasSum
  rw [← cot_series_rep' hx] at h
  rw [← Complex.hasSum_ofReal]
  convert h using 1
  · funext n; push_cast; rfl
  · push_cast; rfl

lemma int_even_odd {f : ℤ → ℝ} {a b : ℝ} (he : HasSum (fun m => f (2 * m)) a)
    (ho : HasSum (fun m => f (2 * m + 1)) b) : HasSum f (a + b) := by
  have := mul_right_injective₀ (two_ne_zero' ℤ)
  replace ho := ((add_left_injective 1).comp this).hasSum_range_iff.2 ho
  refine (this.hasSum_range_iff.2 he).add_isCompl ?_ ho
  have h1 : Set.range (fun x : ℤ => 2 * x) = {n | Even n} := by
    ext n; simp only [Set.mem_range]
    exact ⟨fun ⟨m, hm⟩ => ⟨m, by omega⟩, fun ⟨m, hm⟩ => ⟨m, by omega⟩⟩
  have h2 : Set.range ((fun x : ℤ => x + 1) ∘ fun x : ℤ => 2 * x) = {n | Odd n} := by
    ext n; simp only [Set.mem_range, Function.comp_apply]
    exact ⟨fun ⟨m, hm⟩ => ⟨m, by omega⟩, fun ⟨m, hm⟩ => ⟨m, by omega⟩⟩
  rw [h1, h2]
  exact Int.isCompl_even_odd

lemma mem_ic (p : ℤ) (hp : ¬ (6 : ℤ) ∣ p) :
    (((p : ℝ) / 6 : ℝ) : ℂ) ∈ Complex.integerComplement := by
  rw [Complex.mem_integerComplement_iff]
  rintro ⟨n, hn⟩
  apply hp
  refine ⟨n, ?_⟩
  have : ((p : ℤ) : ℂ) = ((6 * n : ℤ) : ℂ) := by
    push_cast at hn ⊢
    rw [hn]; ring
  exact_mod_cast this

lemma ne_zero_aux (p m : ℤ) (hp : ¬ (6 : ℤ) ∣ p) : (p : ℝ) / 6 + m ≠ 0 := by
  have : ((p + 6 * m : ℤ) : ℝ) ≠ 0 := by
    have : p + 6 * m ≠ 0 := by omega
    exact_mod_cast this
  intro h; apply this; push_cast; linarith

lemma summ_aux (p q : ℤ) (hp : ¬ (6 : ℤ) ∣ p) (hq : ¬ (6 : ℤ) ∣ q) :
    Summable (fun m : ℤ => 1 / ((p : ℝ) / 6 + m) - 1 / ((q : ℝ) / 6 + m)) := by
  rw [← Complex.summable_ofReal]
  have h := (EisensteinSeries.summable_linear_sub_mul_linear_add (1 / 6 : ℂ) (-p) q).mul_left
    ((p : ℂ) / 6 - (q : ℂ) / 6)
  refine h.congr (fun m => ?_)
  have h1 := ne_zero_aux p m hp
  have h2 := ne_zero_aux q m hq
  have h1' : ((p : ℂ) / 6 + m) ≠ 0 := by exact_mod_cast h1
  have h2' : ((q : ℂ) / 6 + m) ≠ 0 := by exact_mod_cast h2
  push_cast
  have e : ((-p : ℂ) * (1 / 6) - m) = -((p : ℂ) / 6 + m) := by ring
  have e2 : ((q : ℂ) * (1 / 6) + m) = ((q : ℂ) / 6 + m) := by ring
  rw [e, e2]
  have hBA : (p : ℂ) / 6 - (q : ℂ) / 6 = ((p : ℂ) / 6 + m) - ((q : ℂ) / 6 + m) := by ring
  rw [hBA]
  generalize (p : ℂ) / 6 + m = A at h1' ⊢
  generalize (q : ℂ) / 6 + m = B at h2' ⊢
  field_simp
  ring

lemma bilateral (p q : ℤ) (hp : ¬ (6 : ℤ) ∣ p) (hq : ¬ (6 : ℤ) ∣ q) :
    HasSum (fun m : ℤ => 1 / ((p : ℝ) / 6 + m) - 1 / ((q : ℝ) / 6 + m))
      (π * Real.cot (π * ((p : ℝ) / 6)) - π * Real.cot (π * ((q : ℝ) / 6))) := by
  set x : ℝ := (p : ℝ) / 6
  set y : ℝ := (q : ℝ) / 6
  set f : ℤ → ℝ := fun m => 1 / (x + m) - 1 / (y + m) with hf
  have hs := summ_aux p q hp hq
  have h1 := hs.hasSum.nat_add_neg
  have hx := cot_hasSum_real x (mem_ic p hp)
  have hy := cot_hasSum_real y (mem_ic q hq)
  have h2 := hx.sub hy
  set g : ℕ → ℝ := fun n => f n + f (-n) with hg
  have e3 : (fun n : ℕ => g (n + 1)) = (fun b : ℕ => 1 / (x - (b + 1)) + 1 / (x + (b + 1))
      - (1 / (y - (b + 1)) + 1 / (y + (b + 1)))) := by
    funext n
    simp only [hg, hf]
    push_cast
    ring
  have h3 : HasSum (fun n : ℕ => g (n + 1))
      (π * Real.cot (π * x) - 1 / x - (π * Real.cot (π * y) - 1 / y)) := by
    rw [e3]; exact h2
  have h4 := (hasSum_nat_add_iff 1).mp h3
  have h5 := h1.unique h4
  have hx0 : x ≠ 0 := by
    have := ne_zero_aux p 0 hp; simp only [Int.cast_zero, add_zero] at this; exact this
  have hy0 : y ≠ 0 := by
    have := ne_zero_aux q 0 hq; simp only [Int.cast_zero, add_zero] at this; exact this
  simp only [Finset.range_one, Finset.sum_singleton] at h5
  push_cast at h5
  have : ∑' m : ℤ, f m = π * Real.cot (π * x) - π * Real.cot (π * y) := by
    simp only [hf]
    linear_combination h5
  rw [← this]
  exact hs.hasSum

lemma cot1 : Real.cot (π * (((1 : ℤ) : ℝ) / 6)) = Real.sqrt 3 := by
  rw [Real.cot_eq_cos_div_sin]
  have : π * (((1 : ℤ) : ℝ) / 6) = π / 6 := by push_cast; ring
  rw [this, Real.cos_pi_div_six, Real.sin_pi_div_six]
  ring

lemma cot4 : Real.cot (π * (((4 : ℤ) : ℝ) / 6)) = -(Real.sqrt 3 / 3) := by
  rw [Real.cot_eq_cos_div_sin]
  have : π * (((4 : ℤ) : ℝ) / 6) = π - π / 3 := by push_cast; ring
  rw [this, Real.cos_pi_sub, Real.sin_pi_sub, Real.cos_pi_div_three, Real.sin_pi_div_three]
  have h3 : Real.sqrt 3 ≠ 0 := by positivity
  field_simp
  rw [Real.sq_sqrt (by norm_num)]

lemma cot7 : Real.cot (π * (((7 : ℤ) : ℝ) / 6)) = Real.sqrt 3 := by
  rw [Real.cot_eq_cos_div_sin]
  have : π * (((7 : ℤ) : ℝ) / 6) = π / 6 + π := by push_cast; ring
  rw [this, Real.cos_add_pi, Real.sin_add_pi, Real.cos_pi_div_six, Real.sin_pi_div_six]
  ring

noncomputable def term (k : ℕ) (n : ℤ) : ℝ :=
  (-1 : ℝ) ^ n.natAbs / ∏ j ∈ Finset.range (k + 1), ((3 * n + 3 * j + 1 : ℤ) : ℝ)

lemma r6 (a m : ℤ) (ha : ¬ (6 : ℤ) ∣ a) : (6 * m + a : ℝ) ≠ 0 := by
  have : 6 * m + a ≠ 0 := by omega
  exact_mod_cast this

lemma key_even (t : ℝ) (h1' : 1 / 6 + t ≠ 0) (h4' : 4 / 6 + t ≠ 0)
    (h1'' : 3 * (2 * t) + 1 ≠ 0) (h4'' : 3 * (2 * t) + 3 + 1 ≠ 0) :
    1 / ((3 * (2 * t) + 1) * (3 * (2 * t) + 3 + 1)) =
      1 / 18 * (1 / (1 / 6 + t) - 1 / (4 / 6 + t)) := by
  rw [div_sub_div _ _ h1' h4', div_mul_div_comm, div_eq_div_iff (mul_ne_zero h1'' h4'')
    (mul_ne_zero (by norm_num) (mul_ne_zero h1' h4'))]
  ring

lemma key_odd (t : ℝ) (h1' : 4 / 6 + t ≠ 0) (h4' : 7 / 6 + t ≠ 0)
    (h1'' : 3 * (2 * t + 1) + 1 ≠ 0) (h4'' : 3 * (2 * t + 1) + 3 + 1 ≠ 0) :
    -1 / ((3 * (2 * t + 1) + 1) * (3 * (2 * t + 1) + 3 + 1)) =
      -(1 / 18) * (1 / (4 / 6 + t) - 1 / (7 / 6 + t)) := by
  rw [neg_div, neg_mul, neg_inj]
  rw [div_sub_div _ _ h1' h4', div_mul_div_comm, div_eq_div_iff (mul_ne_zero h1'' h4'')
    (mul_ne_zero (by norm_num) (mul_ne_zero h1' h4'))]
  ring

lemma base : HasSum (term 1) (4 * Real.sqrt 3 * π / 27) := by
  have he := (bilateral 1 4 (by decide) (by decide)).mul_left (1 / 18)
  have ho := (bilateral 4 7 (by decide) (by decide)).mul_left (-(1 / 18))
  rw [cot1, cot4] at he
  rw [cot4, cot7] at ho
  have h := int_even_odd (f := term 1) (he.congr_fun ?_) (ho.congr_fun ?_)
  · convert h using 1; ring
  · intro m
    have e : Even (2 * m).natAbs := Int.natAbs_even.mpr (even_two_mul m)
    simp only [term, e.neg_one_pow, Finset.prod_range_succ, Finset.prod_range_zero]
    have h1 := r6 1 m (by decide)
    have h4 := r6 4 m (by decide)
    push_cast at h1 h4 ⊢
    simp only [one_mul, add_zero]
    have h1' : (1 / 6 + (m : ℝ)) ≠ 0 := by intro h; apply h1; linarith
    have h4' : (4 / 6 + (m : ℝ)) ≠ 0 := by intro h; apply h4; linarith
    have h1'' : (3 * (2 * (m : ℝ)) + 1) ≠ 0 := by intro h; apply h1; linarith
    have h4'' : (3 * (2 * (m : ℝ)) + 3 + 1) ≠ 0 := by intro h; apply h4; linarith
    rw [key_even _ h1' h4' h1'' h4'']
  · intro m
    have e : Odd (2 * m + 1).natAbs := Int.natAbs_odd.mpr (odd_two_mul_add_one m)
    simp only [term, e.neg_one_pow, Finset.prod_range_succ, Finset.prod_range_zero]
    have h1 := r6 4 m (by decide)
    have h4 := r6 7 m (by decide)
    push_cast at h1 h4 ⊢
    simp only [one_mul, add_zero]
    have h1' : (4 / 6 + (m : ℝ)) ≠ 0 := by intro h; apply h1; linarith
    have h4' : (7 / 6 + (m : ℝ)) ≠ 0 := by intro h; apply h4; linarith
    have h1'' : (3 * (2 * (m : ℝ) + 1) + 1) ≠ 0 := by intro h; apply h1; linarith
    have h4'' : (3 * (2 * (m : ℝ) + 1) + 3 + 1) ≠ 0 := by intro h; apply h4; linarith
    rw [key_odd _ h1' h4' h1'' h4'']

lemma sign_succ (n : ℤ) : (-1 : ℝ) ^ (n + 1).natAbs = -((-1 : ℝ) ^ n.natAbs) := by
  rcases Int.even_or_odd n with h | h
  · rw [(Int.natAbs_odd.mpr (h.add_one)).neg_one_pow, (Int.natAbs_even.mpr h).neg_one_pow]
  · rw [(Int.natAbs_even.mpr (h.add_one)).neg_one_pow, (Int.natAbs_odd.mpr h).neg_one_pow]
    norm_num

lemma prod_ne (k : ℕ) (n : ℤ) : (∏ j ∈ Finset.range k, ((3 * n + 3 * j + 1 : ℤ) : ℝ)) ≠ 0 := by
  rw [Finset.prod_ne_zero_iff]
  intro j _
  have : (3 * n + 3 * j + 1 : ℤ) ≠ 0 := by omega
  exact_mod_cast this

lemma term_succ (k : ℕ) (n : ℤ) :
    term (k + 1) n = (term k n + term k (n + 1)) / (3 * (k + 1)) := by
  simp only [term]
  rw [sign_succ]
  set s : ℝ := (-1 : ℝ) ^ n.natAbs
  set A := ∏ j ∈ Finset.range (k + 1), ((3 * n + 3 * j + 1 : ℤ) : ℝ) with hA
  set B := ∏ j ∈ Finset.range (k + 1), ((3 * (n + 1) + 3 * j + 1 : ℤ) : ℝ) with hB
  set P := ∏ j ∈ Finset.range (k + 1 + 1), ((3 * n + 3 * j + 1 : ℤ) : ℝ) with hP
  have hA0 : A ≠ 0 := prod_ne _ _
  have hB0 : B ≠ 0 := prod_ne _ _
  have hP0 : P ≠ 0 := prod_ne _ _
  have hK : (3 * ((k : ℝ) + 1)) ≠ 0 := by positivity
  set c : ℝ := ((3 * n + 3 * ((k + 1 : ℕ) : ℤ) + 1 : ℤ) : ℝ) with hc
  set d : ℝ := ((3 * n + 3 * ((0 : ℕ) : ℤ) + 1 : ℤ) : ℝ) with hd
  have hPA : P = A * c := Finset.prod_range_succ _ _
  have hPB : P = d * B := by
    rw [hP, Finset.prod_range_succ']
    rw [mul_comm]
    congr 1
    apply Finset.prod_congr rfl
    intro j _
    push_cast
    ring
  have hcd : c - d = 3 * ((k : ℝ) + 1) := by
    simp only [hc, hd]; push_cast; ring
  rw [eq_div_iff hK, neg_div, ← sub_eq_add_neg, div_sub_div _ _ hA0 hB0, div_mul_eq_mul_div,
    div_eq_div_iff hP0 (mul_ne_zero hA0 hB0)]
  linear_combination (-(s * B)) * hPA + (s * A) * hPB - (s * A * B) * hcd

lemma step (k : ℕ) (v : ℝ) (h : HasSum (term k) v) :
    HasSum (term (k + 1)) (2 * v / (3 * (k + 1))) := by
  have h2 : HasSum (fun n : ℤ => term k (n + 1)) v := by
    have := (Equiv.addRight (1 : ℤ)).hasSum_iff.mpr h
    exact this
  have h3 := (h.add h2).div_const (3 * ((k : ℝ) + 1))
  have e : term (k + 1) = fun n => (term k n + term k (n + 1)) / (3 * ((k : ℝ) + 1)) :=
    funext (term_succ k)
  rw [e, show 2 * v / (3 * ((k : ℝ) + 1)) = (v + v) / (3 * ((k : ℝ) + 1)) by ring]
  exact h3

lemma all (k : ℕ) : HasSum (term (k + 1))
    (2 * Real.sqrt 3 * π / 9 / ((3 / 2 : ℝ) ^ (k + 1) * (k + 1).factorial)) := by
  induction k with
  | zero =>
    convert base using 1
    norm_num
    ring
  | succ k ih =>
    have := step (k + 1) _ ih
    convert this using 1
    rw [Nat.factorial_succ]
    push_cast
    have : ((k + 1).factorial : ℝ) ≠ 0 := by positivity
    field_simp
    ring

end Aux248897

open OMA.S_oeis_a248897 in
theorem OMA.solution : type_of% @OMA.S_oeis_a248897.main := by
  intro k hk
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  have h := Aux248897.all m
  have hS : S (m + 1) =
      2 * Real.sqrt 3 * π / 9 / ((3 / 2 : ℝ) ^ (m + 1) * (m + 1).factorial) := h.tsum_eq
  rw [hS]
  have : ((m + 1).factorial : ℝ) ≠ 0 := by positivity
  field_simp
