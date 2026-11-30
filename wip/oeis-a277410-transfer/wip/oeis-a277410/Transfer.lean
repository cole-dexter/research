import Mathlib

/-! Transfer lemmas for rational generating functions (helper for oeis-a277410). -/

namespace OMA.Transfer

open PowerSeries Polynomial

/-- Multiplying by `1 - a X` acts on coefficients as a first difference. -/
lemma one_sub_mul_mk (a : ℚ) (f : ℕ → ℚ) :
    (1 - a • (PowerSeries.X : PowerSeries ℚ)) * PowerSeries.mk f =
      PowerSeries.mk (fun n => f n - if n = 0 then 0 else a * f (n - 1)) := by
  ext n
  rw [sub_mul, one_mul, smul_mul_assoc, map_sub, LinearMap.map_smul_of_tower, coeff_mk, coeff_mk]
  rcases n with _ | n
  · simp
  · rw [PowerSeries.coeff_succ_X_mul, coeff_mk]
    simp

/-- Single-term identity: `Σ_n n^(m) a^n x^n * (1 - a x)^(m+1) = m! a^m x^m` (falling factorial). -/
lemma single (a : ℚ) (m : ℕ) :
    PowerSeries.mk (fun n => a ^ n * (n.descFactorial m : ℚ)) *
        (1 - a • (PowerSeries.X : PowerSeries ℚ)) ^ (m + 1) =
      PowerSeries.C ((m.factorial : ℚ) * a ^ m) * PowerSeries.X ^ m := by
  induction m with
  | zero =>
    rw [zero_add, pow_one, mul_comm, one_sub_mul_mk]
    ext n
    rcases n with _ | n <;> simp [pow_succ] <;> ring
  | succ m ih =>
    have key : (1 - a • (PowerSeries.X : PowerSeries ℚ)) *
        PowerSeries.mk (fun n => a ^ n * (n.descFactorial (m + 1) : ℚ)) =
        PowerSeries.C (((m : ℚ) + 1) * a) * PowerSeries.X *
          PowerSeries.mk (fun n => a ^ n * (n.descFactorial m : ℚ)) := by
      rw [one_sub_mul_mk]
      ext n
      rcases n with _ | n
      · simp [mul_assoc]
      · rw [coeff_mk, mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul, coeff_mk]
        simp only [Nat.succ_ne_zero, if_false, Nat.add_sub_cancel]
        have h1 : ((n + 1).descFactorial (m + 1) : ℚ) = ((n : ℚ) + 1) * n.descFactorial m := by
          rw [Nat.succ_descFactorial_succ]; push_cast; ring
        have h2 : (n.descFactorial (m + 1) : ℚ) = ((n : ℚ) - m) * n.descFactorial m := by
          rw [Nat.descFactorial_succ]
          rcases le_or_gt m n with h | h
          · rw [Nat.cast_mul, Nat.cast_sub h]
          · rw [Nat.descFactorial_eq_zero_iff_lt.mpr h]; simp
        rw [h1, h2, pow_succ]
        ring
    calc PowerSeries.mk (fun n => a ^ n * (n.descFactorial (m + 1) : ℚ)) *
          (1 - a • (PowerSeries.X : PowerSeries ℚ)) ^ (m + 1 + 1)
        = ((1 - a • (PowerSeries.X : PowerSeries ℚ)) *
            PowerSeries.mk (fun n => a ^ n * (n.descFactorial (m + 1) : ℚ))) *
            (1 - a • (PowerSeries.X : PowerSeries ℚ)) ^ (m + 1) := by ring
      _ = PowerSeries.C (((m : ℚ) + 1) * a) * PowerSeries.X *
            (PowerSeries.mk (fun n => a ^ n * (n.descFactorial m : ℚ)) *
              (1 - a • (PowerSeries.X : PowerSeries ℚ)) ^ (m + 1)) := by rw [key]; ring
      _ = _ := by
        rw [ih, Nat.factorial_succ]
        rw [show ((m + 1) * m.factorial : ℕ) = (m + 1) * m.factorial from rfl]
        simp only [map_mul, Nat.cast_mul, pow_succ]
        push_cast
        ring


/-- The polynomial `1 - a X` maps to the power series `1 - a • X`. -/
lemma coe_lin (a : ℚ) :
    ((1 - Polynomial.C a * Polynomial.X : ℚ[X]) : PowerSeries ℚ) =
      1 - a • (PowerSeries.X : PowerSeries ℚ) := by
  rw [Polynomial.coe_sub, Polynomial.coe_one, Polynomial.coe_mul, Polynomial.coe_C,
    Polynomial.coe_X, PowerSeries.smul_eq_C_mul]

lemma natDegree_lin_le (a : ℚ) : (1 - Polynomial.C a * Polynomial.X : ℚ[X]).natDegree ≤ 1 := by
  refine (Polynomial.natDegree_sub_le _ _).trans ?_
  rw [Polynomial.natDegree_one]
  exact max_le (Nat.zero_le _) ((Polynomial.natDegree_C_mul_le _ _).trans Polynomial.natDegree_X_le)

/-- Degree bookkeeping for products. -/
lemma degree_mul_lt {M D : ℚ[X]} {e f : ℕ} (hM : M.degree < e) (hD : D.natDegree ≤ f) :
    (M * D).degree < ((e + f : ℕ) : WithBot ℕ) := by
  by_cases h0 : M = 0
  · subst h0; simp
  have hMn : M.natDegree < e := (Polynomial.natDegree_lt_iff_degree_lt h0).mpr hM
  refine lt_of_le_of_lt Polynomial.degree_le_natDegree ?_
  have := Polynomial.natDegree_mul_le (p := M) (q := D)
  exact_mod_cast (show (M * D).natDegree < e + f by omega)

/-- `f` has a rational g.f. with denominator `(1 - a X)^(d+1)` and numerator of degree `≤ d`. -/
def RatG (a : ℚ) (d : ℕ) (f : ℕ → ℚ) : Prop :=
  ∃ M : ℚ[X], M.degree < ((d + 1 : ℕ) : WithBot ℕ) ∧
    PowerSeries.mk f * (1 - a • (PowerSeries.X : PowerSeries ℚ)) ^ (d + 1) = (M : PowerSeries ℚ)

lemma ratG_add {a : ℚ} {d : ℕ} {f g : ℕ → ℚ} (hf : RatG a d f) (hg : RatG a d g) :
    RatG a d (fun n => f n + g n) := by
  obtain ⟨M, hM, eM⟩ := hf
  obtain ⟨N, hN, eN⟩ := hg
  refine ⟨M + N, lt_of_le_of_lt (Polynomial.degree_add_le _ _) (max_lt hM hN), ?_⟩
  have : PowerSeries.mk (fun n => f n + g n) = PowerSeries.mk f + PowerSeries.mk g := by
    ext n; simp
  rw [this, add_mul, eM, eN, Polynomial.coe_add]

lemma ratG_smul {a : ℚ} {d : ℕ} {f : ℕ → ℚ} (c : ℚ) (hf : RatG a d f) :
    RatG a d (fun n => c * f n) := by
  obtain ⟨M, hM, eM⟩ := hf
  refine ⟨Polynomial.C c * M, lt_of_le_of_lt (by rw [← Polynomial.smul_eq_C_mul]; exact Polynomial.degree_smul_le c M) hM, ?_⟩
  have : PowerSeries.mk (fun n => c * f n) = PowerSeries.C c * PowerSeries.mk f := by
    ext n; simp
  rw [this, mul_assoc, eM, Polynomial.coe_mul, Polynomial.coe_C]

lemma ratG_mono {a : ℚ} {d d' : ℕ} {f : ℕ → ℚ} (hdd : d ≤ d') (hf : RatG a d f) :
    RatG a d' f := by
  obtain ⟨M, hM, eM⟩ := hf
  refine ⟨M * (1 - Polynomial.C a * Polynomial.X) ^ (d' - d), ?_, ?_⟩
  · have h := degree_mul_lt (e := d + 1) (f := d' - d) hM
      ((Polynomial.natDegree_pow_le).trans (by
        have := natDegree_lin_le a
        calc (d' - d) * (1 - Polynomial.C a * Polynomial.X : ℚ[X]).natDegree ≤ (d' - d) * 1 :=
              Nat.mul_le_mul_left _ this
          _ = d' - d := mul_one _))
    rwa [show d + 1 + (d' - d) = d' + 1 by omega] at h
  · rw [Polynomial.coe_mul, Polynomial.coe_pow, coe_lin, ← eM, mul_assoc, ← pow_add,
      show d + 1 + (d' - d) = d' + 1 by omega]

lemma ratG_desc (a : ℚ) {m d : ℕ} (hm : m ≤ d) :
    RatG a d (fun n => a ^ n * (descPochhammer ℚ m).eval (n : ℚ)) := by
  refine ratG_mono hm ⟨Polynomial.C ((m.factorial : ℚ) * a ^ m) * Polynomial.X ^ m, ?_, ?_⟩
  · refine lt_of_le_of_lt (Polynomial.degree_C_mul_X_pow_le m _) ?_
    exact_mod_cast Nat.lt_succ_self m
  · simp only [descPochhammer_eval_eq_descFactorial]
    rw [single, Polynomial.coe_mul, Polynomial.coe_C, Polynomial.coe_pow, Polynomial.coe_X]

/-- Every `a^n q(n)` with `natDegree q ≤ d` has a g.f. with denominator `(1 - a X)^(d+1)`. -/
lemma ratG_poly (a : ℚ) : ∀ (d : ℕ) (q : ℚ[X]), q.natDegree ≤ d →
    RatG a d (fun n => a ^ n * q.eval (n : ℚ)) := by
  intro d
  induction d with
  | zero =>
    intro q hq
    rw [Polynomial.eq_C_of_natDegree_le_zero hq]
    have := ratG_smul (q.coeff 0) (ratG_desc a (m := 0) (d := 0) le_rfl)
    simp only [descPochhammer_zero, Polynomial.eval_one, mul_one] at this
    simpa [Polynomial.eval_C, mul_comm] using this
  | succ d ih =>
    intro q hq
    set c := q.coeff (d + 1)
    set r := q - Polynomial.C c * descPochhammer ℚ (d + 1) with hr
    have hdeg : (descPochhammer ℚ (d + 1)).natDegree = d + 1 := descPochhammer_natDegree ℚ (d + 1)
    have hmon : (descPochhammer ℚ (d + 1)).Monic := monic_descPochhammer ℚ (d + 1)
    have hr_deg : r.natDegree ≤ d := by
      rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
      intro i hi
      rw [hr, Polynomial.coeff_sub, Polynomial.coeff_C_mul]
      rcases (show i = d + 1 ∨ d + 1 < i by omega) with h | h
      · subst h
        have h1 : (descPochhammer ℚ (d + 1)).coeff (d + 1) = 1 := by
          have := hmon.coeff_natDegree; rwa [hdeg] at this
        rw [h1, mul_one, sub_self]
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega),
          Polynomial.coeff_eq_zero_of_natDegree_lt (p := descPochhammer ℚ (d + 1)) (by omega)]
        simp
    have h1 := ratG_mono (Nat.le_succ d) (ih r hr_deg)
    have h2 := ratG_smul c (ratG_desc a (m := d + 1) (d := d + 1) le_rfl)
    have h3 := ratG_add h1 h2
    have hq_eq : q = r + Polynomial.C c * descPochhammer ℚ (d + 1) := by rw [hr]; ring
    have : (fun n : ℕ => a ^ n * q.eval (n : ℚ)) = fun n : ℕ =>
        a ^ n * r.eval (n : ℚ) + c * (a ^ n * (descPochhammer ℚ (d + 1)).eval (n : ℚ)) := by
      funext n
      conv_lhs => rw [hq_eq]
      rw [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C]
      ring
    rw [this]; exact h3

/-- The denominator as a polynomial. -/
noncomputable def den (S : Finset ℚ) (d : ℚ → ℕ) : ℚ[X] :=
  ∏ a ∈ S, (1 - Polynomial.C a * Polynomial.X) ^ (d a + 1)

lemma coe_den (S : Finset ℚ) (d : ℚ → ℕ) :
    ((den S d : ℚ[X]) : PowerSeries ℚ) =
      ∏ a ∈ S, (1 - a • (PowerSeries.X : PowerSeries ℚ)) ^ (d a + 1) := by
  unfold den
  rw [← Polynomial.coeToPowerSeries.ringHom_apply, map_prod]
  refine Finset.prod_congr rfl fun a _ => ?_
  rw [map_pow, Polynomial.coeToPowerSeries.ringHom_apply, coe_lin]

lemma natDegree_den_le (S : Finset ℚ) (d : ℚ → ℕ) :
    (den S d).natDegree ≤ ∑ a ∈ S, (d a + 1) := by
  unfold den
  refine (Polynomial.natDegree_prod_le _ _).trans (Finset.sum_le_sum fun a _ => ?_)
  refine Polynomial.natDegree_pow_le.trans ?_
  have := natDegree_lin_le a
  calc (d a + 1) * (1 - Polynomial.C a * Polynomial.X : ℚ[X]).natDegree ≤ (d a + 1) * 1 :=
        Nat.mul_le_mul_left _ this
    _ = d a + 1 := mul_one _

lemma natDegree_den (S : Finset ℚ) (d : ℚ → ℕ) (hS : ∀ a ∈ S, a ≠ 0) :
    (den S d).natDegree = ∑ a ∈ S, (d a + 1) := by
  unfold den
  have hlin : ∀ a : ℚ, a ≠ 0 → (1 - Polynomial.C a * Polynomial.X : ℚ[X]).natDegree = 1 := by
    intro a ha
    rw [Polynomial.natDegree_sub_eq_right_of_natDegree_lt] <;>
      rw [Polynomial.natDegree_C_mul_X a ha]
    rw [Polynomial.natDegree_one]; exact Nat.one_pos
  rw [Polynomial.natDegree_prod]
  · refine Finset.sum_congr rfl fun a ha => ?_
    rw [Polynomial.natDegree_pow, hlin a (hS a ha), mul_one]
  · intro a ha
    refine pow_ne_zero _ fun h => ?_
    have := hlin a (hS a ha)
    rw [h, Polynomial.natDegree_zero] at this
    exact absurd this (by norm_num)

/-- Core: a finite sum of `a^n q_a(n)` has numerator of degree `< Σ (d_a + 1)`. -/
lemma core (S : Finset ℚ) (d : ℚ → ℕ) (f : ℚ → ℕ → ℚ) (h : ∀ a ∈ S, RatG a (d a) (f a)) :
    ∃ M : ℚ[X], M.degree < ((∑ a ∈ S, (d a + 1) : ℕ) : WithBot ℕ) ∧
      PowerSeries.mk (fun n => ∑ a ∈ S, f a n) * ((den S d : ℚ[X]) : PowerSeries ℚ) =
        (M : PowerSeries ℚ) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    refine ⟨0, by simp, ?_⟩
    have : PowerSeries.mk (fun n => ∑ a ∈ (∅ : Finset ℚ), f a n) = 0 := by ext n; simp
    rw [this, zero_mul, Polynomial.coe_zero]
  | insert a S haS ih =>
    obtain ⟨Ma, hMa, eMa⟩ := h a (Finset.mem_insert_self a S)
    obtain ⟨MS, hMS, eMS⟩ := ih (fun b hb => h b (Finset.mem_insert_of_mem hb))
    set L : ℚ[X] := (1 - Polynomial.C a * Polynomial.X) ^ (d a + 1)
    have hden : den (insert a S) d = L * den S d := by
      unfold den; rw [Finset.prod_insert haS]
    have hL : ((L : ℚ[X]) : PowerSeries ℚ) =
        (1 - a • (PowerSeries.X : PowerSeries ℚ)) ^ (d a + 1) := by
      rw [Polynomial.coe_pow, coe_lin]
    have hLdeg : L.natDegree ≤ d a + 1 := by
      refine Polynomial.natDegree_pow_le.trans ?_
      have := natDegree_lin_le a
      calc (d a + 1) * (1 - Polynomial.C a * Polynomial.X : ℚ[X]).natDegree ≤ (d a + 1) * 1 :=
            Nat.mul_le_mul_left _ this
        _ = d a + 1 := mul_one _
    refine ⟨Ma * den S d + MS * L, ?_, ?_⟩
    · rw [Finset.sum_insert haS]
      refine lt_of_le_of_lt (Polynomial.degree_add_le _ _) (max_lt ?_ ?_)
      · exact degree_mul_lt hMa (natDegree_den_le S d)
      · have := degree_mul_lt hMS hLdeg
        rwa [Nat.add_comm] at this
    · have hmk : PowerSeries.mk (fun n => ∑ b ∈ insert a S, f b n) =
          PowerSeries.mk (f a) + PowerSeries.mk (fun n => ∑ b ∈ S, f b n) := by
        ext n; simp [Finset.sum_insert haS]
      rw [hmk, hden, Polynomial.coe_mul, hL, add_mul, ← mul_assoc, eMa, mul_comm
        ((1 - a • (PowerSeries.X : PowerSeries ℚ)) ^ (d a + 1)), ← mul_assoc, eMS,
        Polynomial.coe_add, Polynomial.coe_mul, Polynomial.coe_mul, hL]

/-- (T1) Transfer lemma. -/
theorem transfer (S : Finset ℚ) (d : ℚ → ℕ) (q : ℚ → ℚ[X])
    (hq : ∀ a ∈ S, (q a).natDegree ≤ d a) (u : ℕ → ℚ)
    (hu : ∀ n, u n = ∑ a ∈ S, a ^ n * (q a).eval (n : ℚ)) (c : ℚ) :
    ∃ M : ℚ[X], M.degree < ((∑ a ∈ S, (d a + 1) : ℕ) : WithBot ℕ) ∧
      (PowerSeries.mk fun n => u n + if n = 0 then c else 0) *
          ∏ a ∈ S, (1 - a • (PowerSeries.X : PowerSeries ℚ)) ^ (d a + 1) =
        ((M + Polynomial.C c * den S d : ℚ[X]) : PowerSeries ℚ) := by
  obtain ⟨M, hM, eM⟩ := core S d (fun a n => a ^ n * (q a).eval (n : ℚ))
    (fun a ha => ratG_poly a (d a) (q a) (hq a ha))
  refine ⟨M, hM, ?_⟩
  have hmk : (PowerSeries.mk fun n => u n + if n = 0 then c else 0) =
      PowerSeries.mk (fun n => ∑ a ∈ S, a ^ n * (q a).eval (n : ℚ)) + PowerSeries.C c := by
    ext n; rw [map_add, coeff_mk, coeff_mk, PowerSeries.coeff_C, hu n]
  rw [hmk, ← coe_den, add_mul, eM, Polynomial.coe_add, Polynomial.coe_mul, Polynomial.coe_C]

/-- (T1) in the requested form: some numerator `N` with `natDegree N ≤ Σ (d_a + 1)`. -/
theorem transfer_le (S : Finset ℚ) (d : ℚ → ℕ) (q : ℚ → ℚ[X])
    (hq : ∀ a ∈ S, (q a).natDegree ≤ d a) (u : ℕ → ℚ)
    (hu : ∀ n, u n = ∑ a ∈ S, a ^ n * (q a).eval (n : ℚ)) (c : ℚ) :
    ∃ N : ℚ[X], N.natDegree ≤ ∑ a ∈ S, (d a + 1) ∧
      (PowerSeries.mk fun n => u n + if n = 0 then c else 0) *
          ∏ a ∈ S, (1 - a • (PowerSeries.X : PowerSeries ℚ)) ^ (d a + 1) = (N : PowerSeries ℚ) := by
  obtain ⟨M, hM, e⟩ := transfer S d q hq u hu c
  refine ⟨M + Polynomial.C c * den S d, ?_, e⟩
  refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
  · by_cases h0 : M = 0
    · simp [h0]
    · exact ((Polynomial.natDegree_lt_iff_degree_lt h0).mpr hM).le
  · exact (Polynomial.natDegree_C_mul_le _ _).trans (natDegree_den_le S d)

/-- (T2) Exact degree: if every `a ∈ S` is nonzero and `c ≠ 0`, then `natDegree N = Σ (d_a + 1)`
and the leading coefficient of `N` is `c` times that of the denominator polynomial. -/
theorem transfer_exact (S : Finset ℚ) (d : ℚ → ℕ) (q : ℚ → ℚ[X])
    (hq : ∀ a ∈ S, (q a).natDegree ≤ d a) (u : ℕ → ℚ)
    (hu : ∀ n, u n = ∑ a ∈ S, a ^ n * (q a).eval (n : ℚ)) (c : ℚ)
    (hS : ∀ a ∈ S, a ≠ 0) (hc : c ≠ 0) :
    ∃ N : ℚ[X], N.natDegree = ∑ a ∈ S, (d a + 1) ∧
      N.leadingCoeff = c * (den S d).leadingCoeff ∧
      (PowerSeries.mk fun n => u n + if n = 0 then c else 0) *
          ∏ a ∈ S, (1 - a • (PowerSeries.X : PowerSeries ℚ)) ^ (d a + 1) = (N : PowerSeries ℚ) := by
  obtain ⟨M, hM, e⟩ := transfer S d q hq u hu c
  have hD0 : den S d ≠ 0 := by
    unfold den
    refine Finset.prod_ne_zero_iff.mpr fun a ha => pow_ne_zero _ fun h => ?_
    have := congrArg (fun p : ℚ[X] => p.coeff 1) h
    simp [Polynomial.coeff_one, hS a ha] at this
  have hdegCD : (Polynomial.C c * den S d).degree = ((∑ a ∈ S, (d a + 1) : ℕ) : WithBot ℕ) := by
    rw [Polynomial.degree_C_mul hc, Polynomial.degree_eq_natDegree hD0, natDegree_den S d hS]
  have hlt : M.degree < (Polynomial.C c * den S d).degree := by rw [hdegCD]; exact hM
  refine ⟨M + Polynomial.C c * den S d, ?_, ?_, e⟩
  · rw [Polynomial.natDegree_add_eq_right_of_degree_lt hlt, Polynomial.natDegree_C_mul hc,
      natDegree_den S d hS]
  · rw [Polynomial.leadingCoeff_add_of_degree_lt hlt, Polynomial.leadingCoeff_mul,
      Polynomial.leadingCoeff_C]

end OMA.Transfer
