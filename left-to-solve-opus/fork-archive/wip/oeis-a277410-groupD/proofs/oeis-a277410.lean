import OMAStatements.S_oeis_a277410

/-!
Skeleton for OEIS A277410 (Hanna's column conjecture). Plan:
* `col k` is the e.g.f. of column `k` (coefficient extraction from `iter n`, stabilized).
* Column ODE (L3): `col k ' = [k = 0] + col k + (Rfam col k) '`, `col k (0) = 0`, derived from the
  iteration by a polynomial Taylor identity (no general bivariate substitution).
* Formal exponential polynomials live in `F := ℚ[x][z]` (outer `z` stands for `e^x`), evaluated
  by the ring hom `ev`. A formal family `α k` solving the same ODE exists with weight bounds
  (L5, from L10 and L11), and `col k = ev (α k)` by uniqueness (L7).
* Borel/Laplace transfer turns the exponential-polynomial shape into the rational o.g.f. (T-lemmas).
-/

namespace OMA.A277410Aux

open OMA.S_oeis_a277410

noncomputable section

/-! ## Basic objects -/

/-- Stabilized coefficient of `x^n y^k` of the fixed point. -/
def a (n k : ℕ) : ℚ := ((iter n).coeff n).coeff k

/-- The e.g.f. of column `k` (coefficients `a n k`). -/
def col (k : ℕ) : PowerSeries ℚ := PowerSeries.mk fun n => a n k

/-- Formal integral of a power series. -/
def integPS (f : PowerSeries ℚ) : PowerSeries ℚ :=
  PowerSeries.mk fun n => if n = 0 then 0 else PowerSeries.coeff (n - 1) f / n

/-- Hasse derivative of a power series: `f^(m) / m!`. -/
def hdPS (m : ℕ) (f : PowerSeries ℚ) : PowerSeries ℚ :=
  ((Nat.factorial m : ℚ)⁻¹) • (⇑(PowerSeries.derivative ℚ))^[m] f

/-- The column right-hand side: `R_k = [y^k] Σ_{m=1..k} y^m (1/m) hd_{m-1}(A) (A - x)^m`,
where `A = Σ_{j<k} c_j y^j` (columns `≥ k` cannot contribute to `y^k`). -/
def Rfam (c : ℕ → PowerSeries ℚ) (k : ℕ) : PowerSeries ℚ :=
  (∑ m ∈ Finset.Icc 1 k,
      Polynomial.C (((m : ℚ)⁻¹) • (1 : PowerSeries ℚ)) * Polynomial.X ^ m *
        (∑ j ∈ Finset.range k, Polynomial.C (hdPS (m - 1) (c j)) * Polynomial.X ^ j) *
        ((∑ j ∈ Finset.range k, Polynomial.C (c j) * Polynomial.X ^ j) -
          Polynomial.C PowerSeries.X) ^ m).coeff k

/-- Formal exponential polynomials: outer variable `z = e^x`, inner variable `x`. -/
abbrev F := Polynomial (Polynomial ℚ)

/-- Evaluation `z ↦ e^x`, `x ↦ X`. -/
def ev : F →+* PowerSeries ℚ :=
  Polynomial.eval₂RingHom Polynomial.coeToPowerSeries.ringHom (PowerSeries.exp ℚ)

/-- Formal `d/dx`: `d (x^m z^a) = m x^(m-1) z^a + a x^m z^a`. -/
def δ (p : F) : F :=
  p.sum fun i q => Polynomial.monomial i (Polynomial.derivative q + Polynomial.C (i : ℚ) * q)

/-- Formal Hasse derivative. -/
def hdF (m : ℕ) (p : F) : F := Polynomial.C (Polynomial.C ((Nat.factorial m : ℚ)⁻¹)) * δ^[m] p

/-- Formal version of `Rfam`. -/
def Rform (β : ℕ → F) (k : ℕ) : F :=
  (∑ m ∈ Finset.Icc 1 k,
      Polynomial.C (Polynomial.C (Polynomial.C ((m : ℚ)⁻¹))) * Polynomial.X ^ m *
        (∑ j ∈ Finset.range k, Polynomial.C (hdF (m - 1) (β j)) * Polynomial.X ^ j) *
        ((∑ j ∈ Finset.range k, Polynomial.C (β j) * Polynomial.X ^ j) -
          Polynomial.C (Polynomial.C Polynomial.X)) ^ m).coeff k

/-- Weight filtration: every `x^m z^i` term has `m + 2 i ≤ w`. -/
def Wt (w : ℕ) (p : F) : Prop :=
  ∀ i, p.coeff i = 0 ∨ (p.coeff i).natDegree + 2 * i ≤ w

/-- Shape of column `k`: constant part `-1`, and `deg p_i + 2 i ≤ 2k+2` for `i ≥ 1`. -/
def Good (k : ℕ) (α : F) : Prop :=
  α.coeff 0 = -1 ∧ ∀ i, 1 ≤ i → α.coeff i = 0 ∨ (α.coeff i).natDegree + 2 * i ≤ 2 * k + 2

/-- `n! [x^n] f` as an ordinary generating function. -/
def Borel (f : PowerSeries ℚ) : PowerSeries ℚ :=
  PowerSeries.mk fun n => (Nat.factorial n : ℚ) * PowerSeries.coeff n f

/-- The denominator of the conjecture. -/
def Dk (k : ℕ) : PowerSeries ℚ :=
  ∏ j ∈ Finset.range (k + 1), (1 - ((j : ℚ) + 1) • PowerSeries.X) ^ (2 * (k - j) + 1)

/-! ## Group A: the iteration (bivariate, hardest) -/

/-- L1 (support). `iter` has no monomial `x^n y^k` with `n ≤ k` at stage `n` (indeed `A - x` only
has monomials with `k ≤ n - 2`). -/
theorem L1_support (n k : ℕ) (h : n ≤ k) : a n k = 0 := by
  sorry

/-- L2 (stabilization): coefficient `n` of `iter i` is final once `i ≥ n`. -/
theorem L2_stable (i n : ℕ) (h : n ≤ i) : (iter i).coeff n = (iter n).coeff n := by
  sorry

/-- L3a (polynomial Taylor formula with a polynomial increment). -/
theorem L3a_taylor (p h : Polynomial (Polynomial ℚ)) (N : ℕ) (hN : p.natDegree ≤ N) :
    p.comp (Polynomial.X + h) =
      ∑ m ∈ Finset.range (N + 1), Polynomial.hasseDeriv m p * h ^ m := by
  sorry

/-- L3b (iteration in Taylor form). -/
theorem L3b_iter_taylor (i N : ℕ) (hN : (integ (iter i)).natDegree ≤ N) :
    iter (i + 1) = Polynomial.X + integ (iter i) +
      ∑ m ∈ Finset.Icc 1 N, Polynomial.hasseDeriv m (integ (iter i)) *
        (Polynomial.C Polynomial.X * (iter i - Polynomial.X)) ^ m := by
  sorry

/-- L3c (column equation, undifferentiated). -/
theorem L3c_column (k : ℕ) :
    col k = (if k = 0 then PowerSeries.X else 0) + integPS (col k) + Rfam col k := by
  sorry

/-- L3d: the formal integral is a right inverse of the derivative. -/
theorem L3d_deriv_integ (f : PowerSeries ℚ) : PowerSeries.derivative ℚ (integPS f) = f := by
  sorry

/-- L3 (column ODE). -/
theorem L3_ode (k : ℕ) :
    PowerSeries.derivative ℚ (col k) =
        PowerSeries.C (if k = 0 then (1 : ℚ) else 0) + col k +
          PowerSeries.derivative ℚ (Rfam col k) ∧
      PowerSeries.constantCoeff (col k) = 0 := by
  sorry

/-- L4 (uniqueness for the ODE `f' = c + f + h'`, `f(0) = 0`). -/
theorem L4_unique (c : ℚ) (f g h : PowerSeries ℚ)
    (hf : PowerSeries.derivative ℚ f = PowerSeries.C c + f + PowerSeries.derivative ℚ h)
    (hg : PowerSeries.derivative ℚ g = PowerSeries.C c + g + PowerSeries.derivative ℚ h)
    (hf0 : PowerSeries.constantCoeff f = 0) (hg0 : PowerSeries.constantCoeff g = 0) : f = g := by
  sorry

/-! ## Group B: evaluation of formal exponential polynomials -/

/-- L8a: `ev` intertwines `δ` and `d/dx`. -/
theorem L8a_ev_δ (p : F) : ev (δ p) = PowerSeries.derivative ℚ (ev p) := by
  sorry

/-- L8: `ev` intertwines the Hasse derivatives. -/
theorem L8_ev_hd (m : ℕ) (p : F) : ev (hdF m p) = hdPS m (ev p) := by
  sorry

/-- L9: `ev` maps `Rform` to `Rfam`. -/
theorem L9_ev_R (β : ℕ → F) (k : ℕ) : ev (Rform β k) = Rfam (fun j => ev (β j)) k := by
  sorry

/-- L4b: constant coefficient of `ev`. -/
theorem L4b_ev_const (p : F) :
    PowerSeries.constantCoeff (ev p) = ∑ i ∈ Finset.range (p.natDegree + 1), (p.coeff i).eval 0 := by
  sorry

/-! ## Group C: weights (formal algebra) -/

/-- L10a: weights add under products. -/
theorem L10a_wt_mul (v w : ℕ) (p q : F) (hp : Wt v p) (hq : Wt w q) : Wt (v + w) (p * q) := by
  sorry

/-- L10b: `δ` does not raise weight. -/
theorem L10b_wt_δ (w : ℕ) (p : F) (hp : Wt w p) : Wt w (δ p) := by
  sorry

/-- L10c: weights are monotone and closed under sums and scalars. -/
theorem L10c_wt_add (w : ℕ) (p q : F) (hp : Wt w p) (hq : Wt w q) : Wt w (p + q) := by
  sorry

/-- L10 (structure of the right-hand side): weight `≤ 2k+2`, resonant `z^1` part of weight
`≤ 2k+1`, and polynomial part with derivative `[k ≥ 1]`. -/
theorem L10_R_structure (β : ℕ → F) (k : ℕ) (hβ : ∀ j < k, Good j (β j)) :
    Wt (2 * k + 2) (Rform β k) ∧
      ((Rform β k).coeff 1 = 0 ∨ ((Rform β k).coeff 1).natDegree + 2 ≤ 2 * k + 1) ∧
      Polynomial.derivative ((Rform β k).coeff 0) = Polynomial.C (if k = 0 then (0 : ℚ) else 1) := by
  sorry

/-- L11 (formal solver of `α' = c + α + ρ'`, `α(0) = 0`, with resonance). -/
theorem L11_solve (k : ℕ) (c : ℚ) (ρ : F) (hw : Wt (2 * k + 2) ρ)
    (hres : ρ.coeff 1 = 0 ∨ (ρ.coeff 1).natDegree + 2 ≤ 2 * k + 1)
    (hpoly : Polynomial.derivative (ρ.coeff 0) = Polynomial.C (1 - c)) :
    ∃ α : F, Good k α ∧ δ α = Polynomial.C (Polynomial.C c) + α + δ ρ ∧
      PowerSeries.constantCoeff (ev α) = 0 := by
  sorry

/-- L5 (recursive construction of the formal columns, from L10 and L11). -/
theorem L5_formal :
    ∃ α : ℕ → F, ∀ k, Good k (α k) ∧
      δ (α k) = Polynomial.C (Polynomial.C (if k = 0 then (1 : ℚ) else 0)) + α k + δ (Rform α k) ∧
      PowerSeries.constantCoeff (ev (α k)) = 0 := by
  sorry

/-- L7 (identification, from L3, L4, L8a, L9 by strong induction). -/
theorem L7_identify (α : ℕ → F) (hα : ∀ k, Good k (α k) ∧
      δ (α k) = Polynomial.C (Polynomial.C (if k = 0 then (1 : ℚ) else 0)) + α k + δ (Rform α k) ∧
      PowerSeries.constantCoeff (ev (α k)) = 0) (k : ℕ) : col k = ev (α k) := by
  sorry

/-! ## Group D: Borel/Laplace transfer -/

/-- First difference: multiplying by `1 - a X`. -/
lemma gd_one_sub_mul_mk (a : ℚ) (f : ℕ → ℚ) :
    (1 - a • (PowerSeries.X : PowerSeries ℚ)) * PowerSeries.mk f =
      PowerSeries.mk (fun n => f n - if n = 0 then 0 else a * f (n - 1)) := by
  ext n
  rw [sub_mul, one_mul, smul_mul_assoc, map_sub, LinearMap.map_smul_of_tower,
    PowerSeries.coeff_mk, PowerSeries.coeff_mk]
  rcases n with _ | n
  · simp
  · rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_mk]
    simp

/-- Single-term identity with falling factorials. -/
lemma gd_single (a : ℚ) (m : ℕ) :
    PowerSeries.mk (fun n => a ^ n * (n.descFactorial m : ℚ)) *
        (1 - a • (PowerSeries.X : PowerSeries ℚ)) ^ (m + 1) =
      PowerSeries.C ((m.factorial : ℚ) * a ^ m) * PowerSeries.X ^ m := by
  induction m with
  | zero =>
    rw [zero_add, pow_one, mul_comm, gd_one_sub_mul_mk]
    ext n
    rcases n with _ | n <;> simp [pow_succ] <;> ring
  | succ m ih =>
    have key : (1 - a • (PowerSeries.X : PowerSeries ℚ)) *
        PowerSeries.mk (fun n => a ^ n * (n.descFactorial (m + 1) : ℚ)) =
        PowerSeries.C (((m : ℚ) + 1) * a) * PowerSeries.X *
          PowerSeries.mk (fun n => a ^ n * (n.descFactorial m : ℚ)) := by
      rw [gd_one_sub_mul_mk]
      ext n
      rcases n with _ | n
      · simp [mul_assoc]
      · rw [PowerSeries.coeff_mk, mul_assoc, PowerSeries.coeff_C_mul,
          PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_mk]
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
        simp only [map_mul, Nat.cast_mul, pow_succ]
        push_cast
        ring

lemma gd_coeff_exp_pow (i l : ℕ) :
    PowerSeries.coeff l (PowerSeries.exp ℚ ^ i) = (i : ℚ) ^ l / (l.factorial : ℚ) := by
  rw [PowerSeries.exp_pow_eq_rescale_exp, PowerSeries.coeff_rescale, PowerSeries.coeff_exp]
  simp [div_eq_mul_inv]

/-- T1: `n! [x^n] (e^(i x) x^m)` has o.g.f. `m! x^m / (1 - i x)^(m+1)`. -/
theorem T1_borel_term (i m : ℕ) :
    Borel (PowerSeries.exp ℚ ^ i * PowerSeries.X ^ m) * (1 - (i : ℚ) • PowerSeries.X) ^ (m + 1) =
      (Nat.factorial m : ℚ) • PowerSeries.X ^ m := by
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · have : Borel (PowerSeries.exp ℚ ^ 0 * PowerSeries.X ^ m) =
        (Nat.factorial m : ℚ) • PowerSeries.X ^ m := by
      ext n
      simp only [Borel, pow_zero, one_mul, PowerSeries.coeff_mk, PowerSeries.coeff_X_pow,
        LinearMap.map_smul_of_tower, smul_eq_mul]
      split_ifs with h
      · subst h; ring
      · ring
    rw [this]; simp
  · have hi' : (i : ℚ) ≠ 0 := by exact_mod_cast hi.ne'
    have hB : Borel (PowerSeries.exp ℚ ^ i * PowerSeries.X ^ m) =
        PowerSeries.C (((i : ℚ) ^ m)⁻¹) *
          PowerSeries.mk (fun n => (i : ℚ) ^ n * (n.descFactorial m : ℚ)) := by
      ext n
      rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_mk]
      simp only [Borel, PowerSeries.coeff_mk, PowerSeries.coeff_mul_X_pow']
      split_ifs with h
      · rw [gd_coeff_exp_pow]
        have hf : ((n - m).factorial : ℚ) * (n.descFactorial m : ℚ) = (n.factorial : ℚ) := by
          exact_mod_cast Nat.factorial_mul_descFactorial h
        have hp : (i : ℚ) ^ n = (i : ℚ) ^ m * (i : ℚ) ^ (n - m) := by
          rw [← pow_add, Nat.add_sub_cancel' h]
        have hfz : ((n - m).factorial : ℚ) ≠ 0 := by positivity
        rw [← hf, hp]
        field_simp
      · push Not at h
        rw [Nat.descFactorial_eq_zero_iff_lt.mpr h]
        simp
    rw [hB, mul_assoc, gd_single, ← mul_assoc, ← map_mul,
      show ((i : ℚ) ^ m)⁻¹ * ((m.factorial : ℚ) * (i : ℚ) ^ m) = (m.factorial : ℚ) by
        field_simp]
    rw [PowerSeries.smul_eq_C_mul]

/-- T2: `Borel` is additive and `ℚ`-linear. -/
theorem T2_borel_add (f g : PowerSeries ℚ) : Borel (f + g) = Borel f + Borel g := by
  ext n; simp [Borel, mul_add]

theorem T2_borel_smul (c : ℚ) (f : PowerSeries ℚ) : Borel (c • f) = c • Borel f := by
  ext n; simp [Borel]; ring

lemma gd_borel_zero : Borel 0 = 0 := by ext n; simp [Borel]

lemma gd_borel_sum {ι : Type*} (s : Finset ι) (f : ι → PowerSeries ℚ) :
    Borel (∑ i ∈ s, f i) = ∑ i ∈ s, Borel (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [gd_borel_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, T2_borel_add, ih]

/-- The polynomial `1 - a X` maps to the power series `1 - a • X`. -/
lemma gd_coe_lin (a : ℚ) :
    ((1 - Polynomial.C a * Polynomial.X : Polynomial ℚ) : PowerSeries ℚ) =
      1 - a • (PowerSeries.X : PowerSeries ℚ) := by
  rw [Polynomial.coe_sub, Polynomial.coe_one, Polynomial.coe_mul, Polynomial.coe_C,
    Polynomial.coe_X, PowerSeries.smul_eq_C_mul]

lemma gd_natDegree_lin (a : ℚ) (ha : a ≠ 0) :
    (1 - Polynomial.C a * Polynomial.X : Polynomial ℚ).natDegree = 1 := by
  rw [Polynomial.natDegree_sub_eq_right_of_natDegree_lt] <;>
    rw [Polynomial.natDegree_C_mul_X a ha]
  rw [Polynomial.natDegree_one]; exact Nat.one_pos

/-- The exponent of the factor `1 - (j+1) X` in `Dk k`. -/
def gdE (k j : ℕ) : ℕ := 2 * (k - j) + 1

/-- The factor `(1 - (j+1) X)^(e_j)` as a polynomial. -/
def gdFac (k j : ℕ) : Polynomial ℚ :=
  (1 - Polynomial.C ((j : ℚ) + 1) * Polynomial.X) ^ gdE k j

/-- The denominator as a polynomial. -/
def gdD (k : ℕ) : Polynomial ℚ := ∏ j ∈ Finset.range (k + 1), gdFac k j

lemma gd_coe_D (k : ℕ) : ((gdD k : Polynomial ℚ) : PowerSeries ℚ) = Dk k := by
  unfold gdD Dk gdFac gdE
  rw [← Polynomial.coeToPowerSeries.ringHom_apply, map_prod]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [map_pow, Polynomial.coeToPowerSeries.ringHom_apply, gd_coe_lin]

lemma gd_natDegree_fac (k j : ℕ) : (gdFac k j).natDegree = gdE k j := by
  unfold gdFac
  rw [Polynomial.natDegree_pow, gd_natDegree_lin _ (by positivity), mul_one]

lemma gd_fac_ne_zero (k j : ℕ) : gdFac k j ≠ 0 := by
  intro h
  have := gd_natDegree_fac k j
  rw [h, Polynomial.natDegree_zero] at this
  unfold gdE at this; omega

lemma gd_sum_E (k : ℕ) : ∑ j ∈ Finset.range (k + 1), gdE k j = (k + 1) ^ 2 := by
  induction k with
  | zero => simp [gdE]
  | succ k ih =>
    rw [Finset.sum_range_succ']
    have : ∑ j ∈ Finset.range (k + 1), gdE (k + 1) (j + 1) = ∑ j ∈ Finset.range (k + 1), gdE k j :=
      Finset.sum_congr rfl fun j _ => by unfold gdE; congr 2; omega
    rw [this, ih]; unfold gdE; ring_nf; omega

lemma gd_natDegree_D (k : ℕ) : (gdD k).natDegree = (k + 1) ^ 2 := by
  unfold gdD
  rw [Polynomial.natDegree_prod _ _ (fun j _ => gd_fac_ne_zero k j)]
  rw [← gd_sum_E k]
  exact Finset.sum_congr rfl fun j _ => gd_natDegree_fac k j

/-- One monomial term `e^(i x) x^m` with `1 ≤ i ≤ k+1` and `m + 2 i ≤ 2k+2`. -/
lemma gd_term (k i m : ℕ) (hi1 : 1 ≤ i) (him : m + 2 * i ≤ 2 * k + 2) :
    ∃ Q : Polynomial ℚ, Borel (PowerSeries.exp ℚ ^ i * PowerSeries.X ^ m) * Dk k =
      (Q : PowerSeries ℚ) ∧ Q.natDegree + 1 ≤ (k + 1) ^ 2 := by
  classical
  set j := i - 1 with hj
  have hjk : j ∈ Finset.range (k + 1) := Finset.mem_range.mpr (by omega)
  have hE : m + 1 ≤ gdE k j := by unfold gdE; omega
  set R := ∏ l ∈ (Finset.range (k + 1)).erase j, gdFac k l
  have hsplit : gdD k = gdFac k j * R := by
    unfold gdD; rw [Finset.mul_prod_erase _ _ hjk]
  have hcast : ((j : ℚ) + 1) = (i : ℚ) := by
    rw [hj]; rw [Nat.cast_sub hi1]; ring
  have hfac : gdFac k j = (1 - Polynomial.C (i : ℚ) * Polynomial.X) ^ (m + 1) *
      (1 - Polynomial.C (i : ℚ) * Polynomial.X) ^ (gdE k j - (m + 1)) := by
    unfold gdFac; rw [hcast, ← pow_add, Nat.add_sub_cancel' hE]
  refine ⟨Polynomial.C (m.factorial : ℚ) * Polynomial.X ^ m *
      ((1 - Polynomial.C (i : ℚ) * Polynomial.X) ^ (gdE k j - (m + 1)) * R), ?_, ?_⟩
  · rw [← gd_coe_D, hsplit, hfac, Polynomial.coe_mul, Polynomial.coe_mul, Polynomial.coe_pow,
      gd_coe_lin, ← mul_assoc, ← mul_assoc, T1_borel_term]
    simp only [Polynomial.coe_mul, Polynomial.coe_C, Polynomial.coe_pow, Polynomial.coe_X,
      gd_coe_lin, PowerSeries.smul_eq_C_mul]
    ring
  · have hR0 : R ≠ 0 := Finset.prod_ne_zero_iff.mpr fun l _ => gd_fac_ne_zero k l
    have hRdeg : R.natDegree + gdE k j = (k + 1) ^ 2 := by
      have h1 := gd_natDegree_D k
      rw [hsplit, Polynomial.natDegree_mul (gd_fac_ne_zero k j) hR0, gd_natDegree_fac] at h1
      omega
    have hlin : (1 - Polynomial.C (i : ℚ) * Polynomial.X : Polynomial ℚ).natDegree = 1 :=
      gd_natDegree_lin _ (by exact_mod_cast (show i ≠ 0 by omega))
    have h1 : (Polynomial.C (m.factorial : ℚ) * Polynomial.X ^ m : Polynomial ℚ).natDegree ≤ m :=
      (Polynomial.natDegree_C_mul_le _ _).trans (by rw [Polynomial.natDegree_X_pow])
    have h2 : ((1 - Polynomial.C (i : ℚ) * Polynomial.X) ^ (gdE k j - (m + 1)) :
        Polynomial ℚ).natDegree ≤ gdE k j - (m + 1) := by
      refine Polynomial.natDegree_pow_le.trans ?_
      rw [hlin, mul_one]
    have := Polynomial.natDegree_mul_le (p := Polynomial.C (m.factorial : ℚ) * Polynomial.X ^ m)
      (q := (1 - Polynomial.C (i : ℚ) * Polynomial.X) ^ (gdE k j - (m + 1)) * R)
    have := Polynomial.natDegree_mul_le
      (p := (1 - Polynomial.C (i : ℚ) * Polynomial.X) ^ (gdE k j - (m + 1))) (q := R)
    omega

/-- A polynomial coefficient `p(x) e^(i x)` with `1 ≤ i` and weight `≤ 2k+2`. -/
lemma gd_poly_term (k i : ℕ) (p : Polynomial ℚ) (hi1 : 1 ≤ i)
    (hp : p = 0 ∨ p.natDegree + 2 * i ≤ 2 * k + 2) :
    ∃ Q : Polynomial ℚ, Borel ((p : PowerSeries ℚ) * PowerSeries.exp ℚ ^ i) * Dk k =
      (Q : PowerSeries ℚ) ∧ Q.natDegree + 1 ≤ (k + 1) ^ 2 := by
  classical
  rcases hp with rfl | hp
  · refine ⟨0, ?_, ?_⟩
    · simp [gd_borel_zero]
    · simp only [Polynomial.natDegree_zero, zero_add]; exact Nat.one_le_pow _ _ (Nat.succ_pos k)
  have hexp : (p : PowerSeries ℚ) * PowerSeries.exp ℚ ^ i =
      ∑ m ∈ Finset.range (p.natDegree + 1),
        p.coeff m • (PowerSeries.exp ℚ ^ i * PowerSeries.X ^ m) := by
    conv_lhs => rw [p.as_sum_range' (p.natDegree + 1) (Nat.lt_succ_self _)]
    rw [← Polynomial.coeToPowerSeries.ringHom_apply, map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Polynomial.coeToPowerSeries.ringHom_apply, ← Polynomial.C_mul_X_pow_eq_monomial,
      Polynomial.coe_mul, Polynomial.coe_C, Polynomial.coe_pow, Polynomial.coe_X,
      PowerSeries.smul_eq_C_mul]
    ring
  have hterm : ∀ m ∈ Finset.range (p.natDegree + 1), ∃ Q : Polynomial ℚ,
      Borel (PowerSeries.exp ℚ ^ i * PowerSeries.X ^ m) * Dk k = (Q : PowerSeries ℚ) ∧
        Q.natDegree + 1 ≤ (k + 1) ^ 2 := fun m hm =>
    gd_term k i m hi1 (by have := Finset.mem_range.mp hm; omega)
  choose! Q hQ using hterm
  refine ⟨∑ m ∈ Finset.range (p.natDegree + 1), Polynomial.C (p.coeff m) * Q m, ?_, ?_⟩
  · rw [hexp, gd_borel_sum, Finset.sum_mul, ← Polynomial.coeToPowerSeries.ringHom_apply, map_sum]
    refine Finset.sum_congr rfl fun m hm => ?_
    rw [T2_borel_smul, smul_mul_assoc, (hQ m hm).1, map_mul,
      Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coeToPowerSeries.ringHom_apply,
      Polynomial.coe_C, PowerSeries.smul_eq_C_mul]
  · have hk : 1 ≤ (k + 1) ^ 2 := Nat.one_le_pow _ _ (Nat.succ_pos k)
    have := Polynomial.natDegree_sum_le_of_forall_le (Finset.range (p.natDegree + 1))
      (fun m => Polynomial.C (p.coeff m) * Q m) (n := (k + 1) ^ 2 - 1)
      (fun m hm => (Polynomial.natDegree_C_mul_le _ _).trans (by have := (hQ m hm).2; omega))
    omega

/-- T4 (degree count): for a `Good k` shape, `Borel (ev α) * Dk k` is a polynomial of exact
degree `(k+1)^2` (the constant part `-1` contributes `-Dk k`, the rest has lower degree). -/
theorem T4_degree (k : ℕ) (α : F) (hα : Good k α) :
    ∃ N : Polynomial ℚ, Borel (ev α) * Dk k = (N : PowerSeries ℚ) ∧ N.natDegree = (k + 1) ^ 2 := by
  classical
  obtain ⟨h0, hi⟩ := hα
  have hev : ev α = ∑ i ∈ Finset.range (α.natDegree + 1),
      ((α.coeff i : Polynomial ℚ) : PowerSeries ℚ) * PowerSeries.exp ℚ ^ i := by
    unfold ev
    rw [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_eq_sum_range]
    rfl
  have hterm : ∀ i ∈ Finset.range α.natDegree, ∃ Q : Polynomial ℚ,
      Borel (((α.coeff (i + 1) : Polynomial ℚ) : PowerSeries ℚ) * PowerSeries.exp ℚ ^ (i + 1)) *
        Dk k = (Q : PowerSeries ℚ) ∧ Q.natDegree + 1 ≤ (k + 1) ^ 2 := fun i _ =>
    gd_poly_term k (i + 1) _ (Nat.succ_pos i) (hi (i + 1) (Nat.succ_pos i))
  choose! Q hQ using hterm
  set R := ∑ i ∈ Finset.range α.natDegree, Q i
  refine ⟨R + (-gdD k), ?_, ?_⟩
  · rw [hev, Finset.sum_range_succ', T2_borel_add, gd_borel_sum, add_mul, Finset.sum_mul,
      h0, pow_zero, mul_one]
    have hB : Borel (((-1 : Polynomial ℚ) : PowerSeries ℚ)) = -1 := by
      ext n; simp [Borel, PowerSeries.coeff_one]
      split_ifs with h <;> simp [h]
    rw [hB, Polynomial.coe_add, Polynomial.coe_neg, gd_coe_D, neg_one_mul]
    congr 1
    rw [← Polynomial.coeToPowerSeries.ringHom_apply, map_sum]
    exact Finset.sum_congr rfl fun i hi' => (hQ i hi').1
  · have hRdeg : R.natDegree < (gdD k).natDegree := by
      rw [gd_natDegree_D]
      have := Polynomial.natDegree_sum_le_of_forall_le (Finset.range α.natDegree) Q
        (n := (k + 1) ^ 2 - 1) (fun i hi' => by have := (hQ i hi').2; omega)
      have hR : R.natDegree ≤ (k + 1) ^ 2 - 1 := this
      have hk : 1 ≤ (k + 1) ^ 2 := Nat.one_le_pow _ _ (Nat.succ_pos k)
      omega
    rw [Polynomial.natDegree_add_eq_right_of_natDegree_lt (by rwa [Polynomial.natDegree_neg]),
      Polynomial.natDegree_neg, gd_natDegree_D]

/-- T5: dividing out `X^(k+1)`. -/
theorem T5_divide (k : ℕ) (N : Polynomial ℚ) (hN : N.natDegree = (k + 1) ^ 2)
    (h0 : ∀ n, n ≤ k → N.coeff n = 0) :
    ∃ P : Polynomial ℚ, P.natDegree = k * (k + 1) ∧ N = P * Polynomial.X ^ (k + 1) := by
  obtain ⟨P, hP⟩ := (Polynomial.X_pow_dvd_iff (n := k + 1)).mpr (fun d hd => h0 d (by omega))
  have hN0 : N ≠ 0 := by
    intro h; rw [h, Polynomial.natDegree_zero] at hN
    have : 1 ≤ (k + 1) ^ 2 := Nat.one_le_pow _ _ (Nat.succ_pos k)
    omega
  have hP0 : P ≠ 0 := by rintro rfl; simp at hP; exact hN0 hP
  refine ⟨P, ?_, by rw [hP, mul_comm]⟩
  have h1 : N.natDegree = P.natDegree + (k + 1) := by
    rw [hP, mul_comm, Polynomial.natDegree_mul_X_pow (k + 1) hP0]
  have h2 : (k + 1) ^ 2 = k * (k + 1) + (k + 1) := by ring
  omega

/-- T6: low coefficients survive multiplication by `Dk k` (no division). -/
theorem T6_low (k : ℕ) (f : PowerSeries ℚ) (h0 : ∀ n, n ≤ k → PowerSeries.coeff n f = 0) :
    ∀ n, n ≤ k → PowerSeries.coeff n (Borel f * Dk k) = 0 := by
  intro n hn
  rw [PowerSeries.coeff_mul]
  refine Finset.sum_eq_zero fun p hp => ?_
  have hp' := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
  simp only [Borel, PowerSeries.coeff_mk]
  rw [h0 p.1 (by omega)]
  simp

/-- T3 (assembly of the transfer), from T4, T5, T6. -/
theorem T3_transfer (k : ℕ) (α : F) (hα : Good k α)
    (h0 : ∀ n, n ≤ k → PowerSeries.coeff n (ev α) = 0) :
    ∃ P : Polynomial ℚ, P.natDegree = k * (k + 1) ∧
      Borel (ev α) * Dk k = (P : PowerSeries ℚ) * PowerSeries.X ^ (k + 1) := by
  obtain ⟨N, hN, hdeg⟩ := T4_degree k α hα
  have hlow : ∀ n, n ≤ k → N.coeff n = 0 := by
    intro n hn
    have := T6_low k (ev α) h0 n hn
    rw [hN, Polynomial.coeff_coe] at this
    exact this
  obtain ⟨P, hP, hNP⟩ := T5_divide k N hdeg hlow
  refine ⟨P, hP, ?_⟩
  rw [hN, hNP, Polynomial.coe_mul, Polynomial.coe_pow, Polynomial.coe_X]

end

end OMA.A277410Aux

open OMA.S_oeis_a277410 in
theorem OMA.solution : type_of% @OMA.S_oeis_a277410.main := by
  intro k
  obtain ⟨α, hα⟩ := OMA.A277410Aux.L5_formal
  have hcol := OMA.A277410Aux.L7_identify α hα k
  have hsupp : ∀ n, n ≤ k → PowerSeries.coeff n (OMA.A277410Aux.ev (α k)) = 0 := by
    intro n hn
    rw [← hcol]
    simp only [OMA.A277410Aux.col, PowerSeries.coeff_mk]
    exact OMA.A277410Aux.L1_support n k hn
  obtain ⟨P, hP, hPeq⟩ := OMA.A277410Aux.T3_transfer k (α k) (hα k).1 hsupp
  refine ⟨P, hP, ?_⟩
  have hB : PowerSeries.mk (fun n => T n k) = OMA.A277410Aux.Borel (OMA.A277410Aux.ev (α k)) := by
    rw [← hcol]
    ext n
    simp only [OMA.A277410Aux.Borel, OMA.A277410Aux.col, PowerSeries.coeff_mk, T,
      OMA.A277410Aux.a]
  rw [hB]
  exact hPeq
