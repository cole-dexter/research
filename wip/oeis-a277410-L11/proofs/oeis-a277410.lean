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
  have hδadd : ∀ p q : F, δ (p + q) = δ p + δ q := by
    intro p q
    unfold δ
    exact Polynomial.sum_add_index p q _ (fun i => by simp) (fun i a b => by
      rw [← map_add]; congr 1; rw [Polynomial.derivative_add, mul_add]; ring)
  have hδmon : ∀ (i : ℕ) (q : Polynomial ℚ), δ (Polynomial.monomial i q) =
      Polynomial.monomial i (Polynomial.derivative q + Polynomial.C (i : ℚ) * q) := by
    intro i q; unfold δ
    exact Polynomial.sum_monomial_index _ _ (by simp)
  have hexp : ∀ i : ℕ, PowerSeries.derivative ℚ (PowerSeries.exp ℚ ^ i) =
      (i : PowerSeries ℚ) * PowerSeries.exp ℚ ^ i := by
    intro i
    induction i with
    | zero => simp
    | succ i ih =>
      rw [pow_succ, Derivation.leibniz, ih, PowerSeries.derivative_exp, smul_eq_mul,
        smul_eq_mul]
      push_cast; ring
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [hδadd, map_add, map_add, hp, hq, map_add]
  | monomial i q =>
    rw [hδmon]
    show Polynomial.eval₂ Polynomial.coeToPowerSeries.ringHom (PowerSeries.exp ℚ)
        (Polynomial.monomial i (Polynomial.derivative q + Polynomial.C (i : ℚ) * q)) =
      PowerSeries.derivative ℚ (Polynomial.eval₂ Polynomial.coeToPowerSeries.ringHom
        (PowerSeries.exp ℚ) (Polynomial.monomial i q))
    rw [Polynomial.eval₂_monomial, Polynomial.eval₂_monomial, Derivation.leibniz, hexp,
      Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coeToPowerSeries.ringHom_apply,
      PowerSeries.derivative_coe, smul_eq_mul, smul_eq_mul, Polynomial.coe_add,
      Polynomial.coe_mul, Polynomial.coe_C, map_natCast]
    ring

/-- L8: `ev` intertwines the Hasse derivatives. -/
theorem L8_ev_hd (m : ℕ) (p : F) : ev (hdF m p) = hdPS m (ev p) := by
  have hit : ∀ (n : ℕ) (p : F),
      ev (δ^[n] p) = (⇑(PowerSeries.derivative ℚ))^[n] (ev p) := by
    intro n
    induction n with
    | zero => intro p; rfl
    | succ n ih =>
      intro p
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', L8a_ev_δ, ih]
  have hC : ∀ c : ℚ, ev (Polynomial.C (Polynomial.C c)) = PowerSeries.C c := by
    intro c
    show Polynomial.eval₂ Polynomial.coeToPowerSeries.ringHom (PowerSeries.exp ℚ)
      (Polynomial.C (Polynomial.C c)) = PowerSeries.C c
    rw [Polynomial.eval₂_C, Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_C]
  rw [hdF, hdPS, map_mul, hit, hC, PowerSeries.smul_eq_C_mul]

/-- L9: `ev` maps `Rform` to `Rfam`. -/
theorem L9_ev_R (β : ℕ → F) (k : ℕ) : ev (Rform β k) = Rfam (fun j => ev (β j)) k := by
  have hC : ∀ c : ℚ, ev (Polynomial.C (Polynomial.C c)) = PowerSeries.C c := by
    intro c
    show Polynomial.eval₂ Polynomial.coeToPowerSeries.ringHom (PowerSeries.exp ℚ)
      (Polynomial.C (Polynomial.C c)) = PowerSeries.C c
    rw [Polynomial.eval₂_C, Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_C]
  have hX : ev (Polynomial.C Polynomial.X) = PowerSeries.X := by
    show Polynomial.eval₂ Polynomial.coeToPowerSeries.ringHom (PowerSeries.exp ℚ)
      (Polynomial.C Polynomial.X) = PowerSeries.X
    rw [Polynomial.eval₂_C, Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_X]
  rw [Rform, Rfam, ← Polynomial.coeff_map]
  congr 1
  simp only [Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_sub,
    Polynomial.map_C, Polynomial.map_X, L8_ev_hd, hC, hX, PowerSeries.smul_eq_C_mul, mul_one]

/-- L4b: constant coefficient of `ev`. -/
theorem L4b_ev_const (p : F) :
    PowerSeries.constantCoeff (ev p) = ∑ i ∈ Finset.range (p.natDegree + 1), (p.coeff i).eval 0 := by
  show PowerSeries.constantCoeff (Polynomial.eval₂ Polynomial.coeToPowerSeries.ringHom
    (PowerSeries.exp ℚ) p) = _
  rw [Polynomial.eval₂_eq_sum_range, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_mul, map_pow, PowerSeries.constantCoeff_exp, one_pow, mul_one,
    Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.constantCoeff_coe,
    Polynomial.coeff_zero_eq_eval_zero]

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

open Polynomial in
theorem L11h_coeff_δ (p : F) (i : ℕ) :
    (δ p).coeff i = derivative (p.coeff i) + C (i : ℚ) * p.coeff i := by
  unfold δ
  rw [Polynomial.sum_def, finsetSum_coeff]
  simp only [coeff_monomial]
  by_cases h : i ∈ p.support
  · rw [Finset.sum_eq_single i]
    · simp
    · intro b _ hb; rw [if_neg hb]
    · intro h'; exact absurd h h'
  · rw [Finset.sum_eq_zero]
    · rw [Polynomial.notMem_support_iff.mp h]; simp
    · intro b hb; rw [if_neg]; rintro rfl; exact h hb

open Polynomial in
theorem L11h_lin (a : ℚ) (ha : a ≠ 0) : ∀ (n : ℕ) (r : Polynomial ℚ), r.natDegree = n →
    ∃ q : Polynomial ℚ, derivative q + C a * q = r ∧ q.natDegree ≤ r.natDegree ∧
      (r = 0 → q = 0) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro r hr
  have hq1 : ∃ q₁ : Polynomial ℚ, derivative q₁ + C a * q₁ = derivative r ∧
      q₁.natDegree ≤ r.natDegree := by
    by_cases h0 : r.natDegree = 0
    · refine ⟨0, ?_, by simp⟩
      rw [derivative_eq_zero.mpr h0]; simp
    · obtain ⟨q₁, h1, h2, -⟩ := ih _ (hr ▸ natDegree_derivative_lt h0) (derivative r) rfl
      exact ⟨q₁, h1, h2.trans (natDegree_derivative_le r |>.trans (Nat.sub_le _ _))⟩
  obtain ⟨q₁, h1, h2⟩ := hq1
  refine ⟨C a⁻¹ * r - C a⁻¹ * q₁, ?_, ?_, ?_⟩
  · have hC : C a * C a⁻¹ = (1 : Polynomial ℚ) := by rw [← map_mul, mul_inv_cancel₀ ha, map_one]
    rw [derivative_sub, derivative_C_mul, derivative_C_mul]
    linear_combination -(C a⁻¹) * h1 + r * hC
  · refine (natDegree_sub_le _ _).trans (max_le (natDegree_C_mul_le _ _) ?_)
    exact (natDegree_C_mul_le _ _).trans h2
  · intro hr0
    subst hr0
    have : q₁.natDegree = 0 := by simpa using h2
    have hq : q₁ = C (q₁.coeff 0) := eq_C_of_natDegree_eq_zero this
    rw [hq, derivative_C, derivative_zero, zero_add, ← map_mul] at h1
    have : a * q₁.coeff 0 = 0 := C_injective (by simpa using h1)
    rw [hq, (mul_eq_zero.mp this).resolve_left ha]; simp

open Polynomial in
theorem L11h_integ (r : Polynomial ℚ) : ∃ P : Polynomial ℚ, derivative P = r := by
  induction r using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨P, hP⟩ := hp; obtain ⟨Q, hQ⟩ := hq
    exact ⟨P + Q, by rw [derivative_add, hP, hQ]⟩
  | monomial n b =>
    refine ⟨monomial (n + 1) (b / ((n : ℚ) + 1)), ?_⟩
    rw [derivative_monomial, Nat.add_sub_cancel]
    congr 1
    push_cast
    field_simp

open Polynomial in
theorem L11h_constCoeff_ev_monomial (i : ℕ) (q : Polynomial ℚ) :
    PowerSeries.constantCoeff (ev (monomial i q)) = q.eval 0 := by
  show PowerSeries.constantCoeff (Polynomial.eval₂ Polynomial.coeToPowerSeries.ringHom
    (PowerSeries.exp ℚ) (monomial i q)) = _
  rw [eval₂_monomial, map_mul, map_pow, PowerSeries.constantCoeff_exp, one_pow, mul_one,
    Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.constantCoeff_coe,
    Polynomial.coeff_zero_eq_eval_zero]

open Polynomial in
/-- L11 (formal solver of `α' = c + α + ρ'`, `α(0) = 0`, with resonance). -/
theorem L11_solve (k : ℕ) (c : ℚ) (ρ : F) (hw : Wt (2 * k + 2) ρ)
    (hres : ρ.coeff 1 = 0 ∨ (ρ.coeff 1).natDegree + 2 ≤ 2 * k + 1)
    (hpoly : Polynomial.derivative (ρ.coeff 0) = Polynomial.C (1 - c)) :
    ∃ α : F, Good k α ∧ δ α = Polynomial.C (Polynomial.C c) + α + δ ρ ∧
      PowerSeries.constantCoeff (ev α) = 0 := by
  have hs : ∀ (a : ℚ) (r : Polynomial ℚ), ∃ q : Polynomial ℚ, a ≠ 0 →
      derivative q + C a * q = r ∧ q.natDegree ≤ r.natDegree ∧ (r = 0 → q = 0) := by
    intro a r
    by_cases ha : a = 0
    · exact ⟨0, fun h => absurd ha h⟩
    · obtain ⟨q, hq⟩ := L11h_lin a ha _ r rfl
      exact ⟨q, fun _ => hq⟩
  choose sol hsol using hs
  obtain ⟨P, hP⟩ := L11h_integ (ρ.coeff 1)
  set rhs : ℕ → Polynomial ℚ := fun i => derivative (ρ.coeff i) + C (i : ℚ) * ρ.coeff i with hrhs
  set q0 : ℕ → Polynomial ℚ := fun i =>
    if i = 0 then -1 else if i = 1 then ρ.coeff 1 + P else sol ((i : ℚ) - 1) (rhs i) with hq0
  set M := ρ.natDegree + 2 with hM
  set S : ℚ := ∑ i ∈ Finset.range M, (q0 i).eval 0 with hS
  set α : F := (∑ i ∈ Finset.range M, monomial i (q0 i)) + monomial 1 (C (-S)) with hα
  have hαc : ∀ i, α.coeff i = (if i < M then q0 i else 0) + (if i = 1 then C (-S) else 0) := by
    intro i
    rw [hα, coeff_add, finsetSum_coeff, coeff_monomial]
    simp only [coeff_monomial]
    rw [Finset.sum_ite_eq' (Finset.range M) i q0]
    simp only [Finset.mem_range]
    by_cases h1 : i = 1 <;> simp [h1, eq_comm]
  have hρ0 : ∀ i, M ≤ i → ρ.coeff i = 0 := fun i hi =>
    coeff_eq_zero_of_natDegree_lt (by omega)
  have hq2 : ∀ i, 2 ≤ i → derivative (q0 i) + C ((i : ℚ) - 1) * q0 i = rhs i ∧
      (q0 i).natDegree ≤ (rhs i).natDegree ∧ (rhs i = 0 → q0 i = 0) := by
    intro i hi
    have hne : (i : ℚ) - 1 ≠ 0 := by
      have : (2 : ℚ) ≤ i := by exact_mod_cast hi
      linarith
    have : q0 i = sol ((i : ℚ) - 1) (rhs i) := by
      rw [hq0]; simp only; rw [if_neg (by omega), if_neg (by omega)]
    rw [this]; exact hsol _ _ hne
  have hode : δ α = C (C c) + α + δ ρ := by
    ext1 i
    rw [coeff_add, coeff_add, L11h_coeff_δ, L11h_coeff_δ, hαc, coeff_C]
    rcases Nat.lt_or_ge i 2 with hi | hi
    · interval_cases i
      · have h0M : 0 < M := by omega
        simp only [h0M, if_true, hq0, if_true]
        simp only [zero_ne_one, if_false, add_zero, derivative_neg, derivative_one, neg_zero,
          Nat.cast_zero, map_zero, zero_mul, hpoly]
        rw [map_sub, map_one]; ring
      · have h1M : 1 < M := by omega
        simp only [h1M, if_true, hq0, one_ne_zero, if_false, if_true]
        rw [derivative_add, derivative_add, derivative_C, hP]
        push_cast; simp; ring
    · have hi0 : i ≠ 0 := by omega
      have hi1 : i ≠ 1 := by omega
      simp only [hi0, hi1, if_false, add_zero, zero_add]
      by_cases hiM : i < M
      · simp only [hiM, if_true]
        obtain ⟨h1, -, -⟩ := hq2 i hi
        rw [map_sub, map_one] at h1
        rw [hrhs] at h1
        simp only at h1
        linear_combination h1
      · simp only [hiM, if_false]
        rw [hρ0 i (by omega)]; simp
  refine ⟨α, ⟨?_, ?_⟩, hode, ?_⟩
  · rw [hαc]; simp [hq0, show 0 < M by omega]
  · intro i hi
    rcases Nat.lt_or_ge i 2 with hi2 | hi2
    · have : i = 1 := by omega
      subst this
      right
      rw [hαc]
      simp only [show 1 < M by omega, if_true, hq0, one_ne_zero, if_false]
      rcases hres with h | h
      · have hP0 : P.natDegree = 0 := derivative_eq_zero.mp (hP.trans h)
        rw [h, zero_add]
        refine le_trans (Nat.add_le_add_right ((natDegree_add_le _ _).trans
          (max_le hP0.le (natDegree_C _).le)) 2) (by omega)
      · have hPd : P.natDegree ≤ (ρ.coeff 1).natDegree + 1 := by
          have := natDegree_derivative P
          rw [hP] at this; omega
        have := (natDegree_add_le (ρ.coeff 1 + P) (C (-S))).trans
          (max_le ((natDegree_add_le _ _).trans (max_le (by omega) hPd)) (by simp))
        omega
    · have hi0 : i ≠ 0 := by omega
      have hi1 : i ≠ 1 := by omega
      rw [hαc]
      simp only [hi1, if_false, add_zero]
      by_cases hiM : i < M
      · simp only [hiM, if_true]
        obtain ⟨-, h2, h3⟩ := hq2 i hi2
        rcases hw i with h | h
        · left; apply h3; rw [hrhs]; simp [h]
        · right
          have : (rhs i).natDegree ≤ (ρ.coeff i).natDegree := by
            rw [hrhs]
            exact (natDegree_add_le _ _).trans (max_le ((natDegree_derivative_le _).trans
              (Nat.sub_le _ _)) (natDegree_C_mul_le _ _))
          omega
      · left; simp [hiM]
  · rw [hα, map_add, map_add, map_sum, map_sum]
    simp only [L11h_constCoeff_ev_monomial, eval_C]
    rw [← hS]; ring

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

/-- T1: `n! [x^n] (e^(i x) x^m)` has o.g.f. `m! x^m / (1 - i x)^(m+1)`. -/
theorem T1_borel_term (i m : ℕ) :
    Borel (PowerSeries.exp ℚ ^ i * PowerSeries.X ^ m) * (1 - (i : ℚ) • PowerSeries.X) ^ (m + 1) =
      (Nat.factorial m : ℚ) • PowerSeries.X ^ m := by
  sorry

/-- T2: `Borel` is additive and `ℚ`-linear. -/
theorem T2_borel_add (f g : PowerSeries ℚ) : Borel (f + g) = Borel f + Borel g := by
  sorry

theorem T2_borel_smul (c : ℚ) (f : PowerSeries ℚ) : Borel (c • f) = c • Borel f := by
  sorry

/-- T4 (degree count): for a `Good k` shape, `Borel (ev α) * Dk k` is a polynomial of exact
degree `(k+1)^2` (the constant part `-1` contributes `-Dk k`, the rest has lower degree). -/
theorem T4_degree (k : ℕ) (α : F) (hα : Good k α) :
    ∃ N : Polynomial ℚ, Borel (ev α) * Dk k = (N : PowerSeries ℚ) ∧ N.natDegree = (k + 1) ^ 2 := by
  sorry

/-- T5: dividing out `X^(k+1)`. -/
theorem T5_divide (k : ℕ) (N : Polynomial ℚ) (hN : N.natDegree = (k + 1) ^ 2)
    (h0 : ∀ n, n ≤ k → N.coeff n = 0) :
    ∃ P : Polynomial ℚ, P.natDegree = k * (k + 1) ∧ N = P * Polynomial.X ^ (k + 1) := by
  sorry

/-- T6: low coefficients survive multiplication by `Dk k` (no division). -/
theorem T6_low (k : ℕ) (f : PowerSeries ℚ) (h0 : ∀ n, n ≤ k → PowerSeries.coeff n f = 0) :
    ∀ n, n ≤ k → PowerSeries.coeff n (Borel f * Dk k) = 0 := by
  sorry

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
