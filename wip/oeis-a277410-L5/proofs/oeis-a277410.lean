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

/-! ### Helpers for Group C (weights) and L4b -/

theorem wtc_add {w i : ℕ} {s t : Polynomial ℚ} (hs : s = 0 ∨ s.natDegree + 2 * i ≤ w)
    (ht : t = 0 ∨ t.natDegree + 2 * i ≤ w) : s + t = 0 ∨ (s + t).natDegree + 2 * i ≤ w := by
  rcases hs with rfl | hs
  · simpa using ht
  rcases ht with rfl | ht
  · simpa using Or.inr hs
  right
  have h := Polynomial.natDegree_add_le s t
  rcases le_total s.natDegree t.natDegree with hst | hst
  · rw [max_eq_right hst] at h; omega
  · rw [max_eq_left hst] at h; omega

theorem coeff_δ (p : F) (i : ℕ) :
    (δ p).coeff i = Polynomial.derivative (p.coeff i) + Polynomial.C (i : ℚ) * p.coeff i := by
  unfold δ
  rw [Polynomial.sum_def, Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_monomial]
  by_cases h : i ∈ p.support
  · rw [Finset.sum_eq_single i]
    · simp
    · intro b _ hb; rw [if_neg hb]
    · intro h'; exact absurd h h'
  · rw [Finset.sum_eq_zero]
    · rw [Polynomial.notMem_support_iff.mp h]; simp
    · intro b hb; rw [if_neg]; rintro rfl; exact h hb

/-- L4b: constant coefficient of `ev`. -/
theorem L4b_ev_const (p : F) :
    PowerSeries.constantCoeff (ev p) = ∑ i ∈ Finset.range (p.natDegree + 1), (p.coeff i).eval 0 := by
  unfold ev
  rw [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_eq_sum_range, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_mul, map_pow, PowerSeries.constantCoeff_exp, one_pow, mul_one,
    Polynomial.coeToPowerSeries.ringHom_apply, ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
    Polynomial.coeff_coe, Polynomial.coeff_zero_eq_eval_zero]

/-! ## Group C: weights (formal algebra) -/

/-- L10a: weights add under products. -/
theorem L10a_wt_mul (v w : ℕ) (p q : F) (hp : Wt v p) (hq : Wt w q) : Wt (v + w) (p * q) := by
  intro i
  rw [Polynomial.coeff_mul]
  refine Finset.sum_induction _ (fun c : Polynomial ℚ => c = 0 ∨ c.natDegree + 2 * i ≤ v + w)
    (fun a b ha hb => wtc_add ha hb) (Or.inl rfl) ?_
  intro x hx
  have hxi := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
  rcases hp x.1 with h1 | h1
  · left; simp [h1]
  rcases hq x.2 with h2 | h2
  · left; simp [h2]
  right
  have := Polynomial.natDegree_mul_le (p := p.coeff x.1) (q := q.coeff x.2)
  omega

/-- L10b: `δ` does not raise weight. -/
theorem L10b_wt_δ (w : ℕ) (p : F) (hp : Wt w p) : Wt w (δ p) := by
  intro i
  rw [coeff_δ]
  rcases hp i with h | h
  · left; simp [h]
  apply wtc_add
  · rcases eq_or_ne (Polynomial.derivative (p.coeff i)) 0 with h0 | h0
    · exact Or.inl h0
    · right; have := Polynomial.natDegree_derivative_le (p.coeff i); omega
  · right; have := Polynomial.natDegree_C_mul_le (i : ℚ) (p.coeff i); omega

/-- L10c: weights are monotone and closed under sums and scalars. -/
theorem L10c_wt_add (w : ℕ) (p q : F) (hp : Wt w p) (hq : Wt w q) : Wt w (p + q) := by
  intro i
  rw [Polynomial.coeff_add]
  exact wtc_add (hp i) (hq i)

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

/-! ### Helpers for L5: the recursive construction -/

/-- `Rform β k` only depends on `β j` for `j < k`. -/
theorem Rform_congr (β β' : ℕ → F) (k : ℕ) (h : ∀ j < k, β j = β' j) :
    Rform β k = Rform β' k := by
  have h1 : ∀ m, ∑ j ∈ Finset.range k, Polynomial.C (hdF (m - 1) (β j)) * Polynomial.X ^ j =
      ∑ j ∈ Finset.range k, Polynomial.C (hdF (m - 1) (β' j)) * Polynomial.X ^ j := fun m =>
    Finset.sum_congr rfl fun j hj => by rw [h j (Finset.mem_range.mp hj)]
  have h2 : ∑ j ∈ Finset.range k, Polynomial.C (β j) * Polynomial.X ^ j =
      ∑ j ∈ Finset.range k, Polynomial.C (β' j) * Polynomial.X ^ j :=
    Finset.sum_congr rfl fun j hj => by rw [h j (Finset.mem_range.mp hj)]
  unfold Rform
  simp only [h1, h2]

/-- The forcing constant of column `k`. -/
def cK (k : ℕ) : ℚ := if k = 0 then 1 else 0

/-- The hypotheses of `L11_solve` for column `k` and right-hand side `ρ`. -/
def SolveHyp (k : ℕ) (ρ : F) : Prop :=
  Wt (2 * k + 2) ρ ∧ (ρ.coeff 1 = 0 ∨ (ρ.coeff 1).natDegree + 2 ≤ 2 * k + 1) ∧
    Polynomial.derivative (ρ.coeff 0) = Polynomial.C (1 - cK k)

open Classical in
/-- A chosen solution of the column ODE (junk `0` when the hypotheses fail). -/
def solK (k : ℕ) (ρ : F) : F :=
  if h : SolveHyp k ρ then Classical.choose (L11_solve k (cK k) ρ h.1 h.2.1 h.2.2) else 0

theorem solK_spec (k : ℕ) (ρ : F) (h : SolveHyp k ρ) :
    Good k (solK k ρ) ∧
      δ (solK k ρ) = Polynomial.C (Polynomial.C (cK k)) + solK k ρ + δ ρ ∧
      PowerSeries.constantCoeff (ev (solK k ρ)) = 0 := by
  unfold solK
  rw [dif_pos h]
  exact Classical.choose_spec (L11_solve k (cK k) ρ h.1 h.2.1 h.2.2)

/-- The formal columns, by strong recursion. -/
def colF : ℕ → F
  | k => solK k (Rform (fun j => if _h : j < k then colF j else 0) k)

/-- L5 (recursive construction of the formal columns, from L10 and L11). -/
theorem L5_formal :
    ∃ α : ℕ → F, ∀ k, Good k (α k) ∧
      δ (α k) = Polynomial.C (Polynomial.C (if k = 0 then (1 : ℚ) else 0)) + α k + δ (Rform α k) ∧
      PowerSeries.constantCoeff (ev (α k)) = 0 := by
  refine ⟨colF, fun k => ?_⟩
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    have hR : Rform (fun j => if _h : j < k then colF j else 0) k = Rform colF k :=
      Rform_congr _ _ k fun j hj => by simp [hj]
    have hk : colF k = solK k (Rform colF k) := by rw [colF, hR]
    have hgood : ∀ j < k, Good j (colF j) := fun j hj => (ih j hj).1
    obtain ⟨hw, hres, hpoly⟩ := L10_R_structure colF k hgood
    have hyp : SolveHyp k (Rform colF k) := by
      refine ⟨hw, hres, ?_⟩
      rw [hpoly]; unfold cK; split_ifs <;> norm_num
    obtain ⟨h1, h2, h3⟩ := solK_spec k _ hyp
    rw [hk]
    exact ⟨h1, h2, h3⟩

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
