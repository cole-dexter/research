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

theorem L3a_taylor (p h : Polynomial (Polynomial ℚ)) (N : ℕ) (hN : p.natDegree ≤ N) :
    p.comp (Polynomial.X + h) =
      ∑ m ∈ Finset.range (N + 1), Polynomial.hasseDeriv m p * h ^ m := by
  conv_lhs => rw [p.as_sum_range' (N + 1) (by omega)]
  conv_rhs => rw [p.as_sum_range' (N + 1) (by omega)]
  simp only [map_sum, Polynomial.sum_comp, Finset.sum_mul, Polynomial.monomial_comp,
    Polynomial.hasseDeriv_monomial]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun n hn => ?_)
  rw [add_comm, add_pow, Finset.mul_sum]
  have hn' : n + 1 ≤ N + 1 := by simp at hn; omega
  rw [← Finset.sum_range_add_sum_Ico _ hn']
  have hz : ∑ x ∈ Finset.Ico (n + 1) (N + 1),
      (Polynomial.monomial (n - x)) ((n.choose x : Polynomial ℚ) * p.coeff n) * h ^ x = 0 := by
    apply Finset.sum_eq_zero
    intro m hm
    simp at hm
    rw [Nat.choose_eq_zero_of_lt (by omega)]
    simp
  rw [hz, add_zero]
  refine Finset.sum_congr rfl (fun m hm => ?_)
  simp at hm
  rw [← Polynomial.C_mul_X_pow_eq_monomial]
  simp only [Polynomial.C_mul, Polynomial.C_eq_natCast]
  ring

theorem L3b_iter_taylor (i N : ℕ) (hN : (integ (iter i)).natDegree ≤ N) :
    iter (i + 1) = Polynomial.X + integ (iter i) +
      ∑ m ∈ Finset.Icc 1 N, Polynomial.hasseDeriv m (integ (iter i)) *
        (Polynomial.C Polynomial.X * (iter i - Polynomial.X)) ^ m := by
  have harg : Polynomial.C Polynomial.X * iter i + Polynomial.C (1 - Polynomial.X) * Polynomial.X =
      Polynomial.X + Polynomial.C Polynomial.X * (iter i - Polynomial.X) := by
    rw [map_sub, map_one]; ring
  rw [iter, harg, L3a_taylor _ _ N hN, Finset.sum_range_succ', add_assoc]
  congr 1
  rw [add_comm]
  congr 1
  · simp
  · rw [← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_eq_sum_range]
    refine Finset.sum_congr (by simp) (fun m _ => ?_)
    rw [add_comm 1 m]

open Polynomial in
theorem integ_coeff_succ (p : Polynomial (Polynomial ℚ)) (n : ℕ) :
    (integ p).coeff (n + 1) = C (((n : ℚ) + 1)⁻¹) * p.coeff n := by
  unfold integ
  rw [Polynomial.sum_def, finsetSum_coeff]
  simp only [coeff_monomial]
  rw [Finset.sum_eq_single n]
  · simp
  · intro b _ hb; simp [hb]
  · intro h; simp [Polynomial.notMem_support_iff.mp h]

open Polynomial in
theorem integ_coeff_zero (p : Polynomial (Polynomial ℚ)) : (integ p).coeff 0 = 0 := by
  unfold integ
  rw [Polynomial.sum_def, finsetSum_coeff]
  simp [coeff_monomial]

open Polynomial in
theorem integ_add (p q : Polynomial (Polynomial ℚ)) : integ (p + q) = integ p + integ q := by
  ext n : 1
  rcases n with _ | n
  · simp [integ_coeff_zero]
  · simp [integ_coeff_succ, mul_add]

open Polynomial in
theorem integ_sub (p q : Polynomial (Polynomial ℚ)) : integ (p - q) = integ p - integ q := by
  ext n : 1
  rcases n with _ | n
  · simp [integ_coeff_zero]
  · simp [integ_coeff_succ, mul_sub]

open Polynomial in
theorem dvd_integ (a : ℕ) (p : Polynomial (Polynomial ℚ)) (h : X ^ a ∣ p) : X ^ (a + 1) ∣ integ p := by
  rw [Polynomial.X_pow_dvd_iff] at h ⊢
  intro d hd
  rcases d with _ | d
  · exact integ_coeff_zero p
  · rw [integ_coeff_succ, h d (by omega), mul_zero]

open Polynomial in
theorem dvd_comp (a : ℕ) (q S : Polynomial (Polynomial ℚ)) (hq : X ^ a ∣ q) (hS : X ∣ S) :
    X ^ a ∣ q.comp S := by
  obtain ⟨r, rfl⟩ := hq
  rw [mul_comp, X_pow_comp]
  exact Dvd.dvd.mul_right (pow_dvd_pow_of_dvd hS a) _

open Polynomial in
theorem iter_coeff_zero (i : ℕ) : (iter i).coeff 0 = 0 := by
  induction i with
  | zero => simp [iter]
  | succ i ih =>
    rw [iter, coeff_add, coeff_X_zero, zero_add, coeff_zero_eq_eval_zero, eval_comp]
    have h0 : (C X * iter i + C (1 - X) * X : Polynomial (Polynomial ℚ)).eval 0 = 0 := by
      simp [← coeff_zero_eq_eval_zero, ih]
    rw [h0, ← coeff_zero_eq_eval_zero, integ_coeff_zero]

open Polynomial in
theorem X_dvd_arg (i : ℕ) : (X : Polynomial (Polynomial ℚ)) ∣ C X * iter i + C (1 - X) * X := by
  rw [X_dvd_iff]
  simp [iter_coeff_zero]

open Polynomial in
theorem X_sq_dvd_integ (i : ℕ) : (X : Polynomial (Polynomial ℚ)) ^ 2 ∣ integ (iter i) := by
  have : (X : Polynomial (Polynomial ℚ)) ^ 1 ∣ iter i := by
    rw [pow_one, X_dvd_iff]; exact iter_coeff_zero i
  simpa using dvd_integ 1 _ this

-- G(u) - G(v) is divisible by X * (u - v) when X^2 divides G and X divides u, v.
open Polynomial in
theorem comp_sub_dvd (G u v : Polynomial (Polynomial ℚ)) (hG : X ^ 2 ∣ G) (hu : X ∣ u) (hv : X ∣ v) :
    X * (u - v) ∣ G.comp u - G.comp v := by
  obtain ⟨H, rfl⟩ := hG
  simp only [mul_comp, X_pow_comp]
  have h1 : u - v ∣ H.comp u - H.comp v := by
    have := Polynomial.sub_dvd_eval_sub u v (H.map C)
    simpa [eval_map, comp] using this
  have e : u ^ 2 * H.comp u - v ^ 2 * H.comp v =
      u ^ 2 * (H.comp u - H.comp v) + (u - v) * ((u + v) * H.comp v) := by ring
  rw [e]
  obtain ⟨a, ha⟩ := hu
  obtain ⟨b, hb⟩ := hv
  obtain ⟨t, ht⟩ := h1
  refine dvd_add ?_ ?_
  · rw [ht, ha]; exact ⟨X * a ^ 2 * t, by ring⟩
  · rw [ha, hb] at *
    exact ⟨(a + b) * H.comp (X * b), by ring⟩

open Polynomial in
theorem iter_step_dvd (i : ℕ) : (X : Polynomial (Polynomial ℚ)) ^ (i + 1) ∣ iter (i + 1) - iter i := by
  induction i with
  | zero =>
    have hS := X_dvd_arg 0
    rw [iter, iter, add_sub_cancel_left, zero_add, pow_one]
    have := dvd_comp 2 (integ (iter 0)) _ (X_sq_dvd_integ 0) hS
    exact (dvd_pow_self X (by norm_num)).trans this
  | succ i ih =>
    have e : iter (i + 1 + 1) - iter (i + 1) =
        (integ (iter (i + 1)) - integ (iter i)).comp (C X * iter (i + 1) + C (1 - X) * X) +
        ((integ (iter i)).comp (C X * iter (i + 1) + C (1 - X) * X) -
          (integ (iter i)).comp (C X * iter i + C (1 - X) * X)) := by
      have h1 : iter (i + 1 + 1) = X + (integ (iter (i + 1))).comp
          (C X * iter (i + 1) + C (1 - X) * X) := rfl
      have h2 : iter (i + 1) = X + (integ (iter i)).comp (C X * iter i + C (1 - X) * X) := rfl
      rw [h1]
      rw [show (X + (integ (iter (i + 1))).comp (C X * iter (i + 1) + C (1 - X) * X)) - iter (i + 1) =
        (X + (integ (iter (i + 1))).comp (C X * iter (i + 1) + C (1 - X) * X)) -
          (X + (integ (iter i)).comp (C X * iter i + C (1 - X) * X)) from
        congrArg (fun t => (X + (integ (iter (i + 1))).comp (C X * iter (i + 1) + C (1 - X) * X)) - t) h2]
      rw [sub_comp]; ring
    rw [e]
    refine dvd_add ?_ ?_
    · rw [← integ_sub]
      exact dvd_comp _ _ _ (dvd_integ _ _ ih) (X_dvd_arg (i + 1))
    · have := comp_sub_dvd (integ (iter i)) _ _ (X_sq_dvd_integ i) (X_dvd_arg (i + 1)) (X_dvd_arg i)
      refine Dvd.dvd.trans ?_ this
      have e2 : C X * iter (i + 1) + C (1 - X) * X - (C X * iter i + C (1 - X) * X) =
          C X * (iter (i + 1) - iter i) := by ring
      rw [e2, pow_succ, mul_comm (X ^ (i + 1)) X]
      exact mul_dvd_mul_left X (Dvd.dvd.mul_left ih _)

theorem L2_stable (i n : ℕ) (h : n ≤ i) : (iter i).coeff n = (iter n).coeff n := by
  induction i, h using Nat.le_induction with
  | base => rfl
  | succ i hni ih =>
    rw [← ih]
    have := iter_step_dvd i
    rw [Polynomial.X_pow_dvd_iff] at this
    have := this n (by omega)
    rw [Polynomial.coeff_sub, sub_eq_zero] at this
    exact this

def Ex (e : ℤ) (p : Polynomial (Polynomial ℚ)) : Prop :=
  ∀ n k, (p.coeff n).coeff k ≠ 0 → e ≤ (n : ℤ) - k

theorem Ex_zero (e : ℤ) : Ex e 0 := by intro n k h; simp at h

theorem Ex_mono {e e' : ℤ} {p : Polynomial (Polynomial ℚ)} (h : e' ≤ e) (hp : Ex e p) : Ex e' p :=
  fun n k hnk => le_trans h (hp n k hnk)

theorem Ex_add {e : ℤ} {p q : Polynomial (Polynomial ℚ)} (hp : Ex e p) (hq : Ex e q) : Ex e (p + q) := by
  intro n k h
  rw [Polynomial.coeff_add, Polynomial.coeff_add] at h
  by_cases h1 : (p.coeff n).coeff k = 0
  · rw [h1, zero_add] at h; exact hq n k h
  · exact hp n k h1

theorem Ex_neg {e : ℤ} {p : Polynomial (Polynomial ℚ)} (hp : Ex e p) : Ex e (-p) := by
  intro n k h
  rw [Polynomial.coeff_neg, Polynomial.coeff_neg, neg_ne_zero] at h
  exact hp n k h

theorem Ex_sub {e : ℤ} {p q : Polynomial (Polynomial ℚ)} (hp : Ex e p) (hq : Ex e q) : Ex e (p - q) := by
  rw [sub_eq_add_neg]; exact Ex_add hp (Ex_neg hq)

theorem Ex_sum {e : ℤ} {ι : Type*} (s : Finset ι) (f : ι → Polynomial (Polynomial ℚ))
    (h : ∀ i ∈ s, Ex e (f i)) : Ex e (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Ex_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact Ex_add (h a (by simp)) (ih (fun i hi => h i (by simp [hi])))

theorem Ex_mul {e1 e2 : ℤ} {p q : Polynomial (Polynomial ℚ)} (hp : Ex e1 p) (hq : Ex e2 q) :
    Ex (e1 + e2) (p * q) := by
  intro n k h
  rw [Polynomial.coeff_mul, Polynomial.finsetSum_coeff] at h
  obtain ⟨⟨a, b⟩, hab, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  rw [Polynomial.coeff_mul] at hne
  obtain ⟨⟨k1, k2⟩, hk, hne2⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hab hk
  have h1 := hp a k1 (left_ne_zero_of_mul hne2)
  have h2 := hq b k2 (right_ne_zero_of_mul hne2)
  simp only at hab hk h1 h2
  omega

theorem Ex_pow {e : ℤ} {p : Polynomial (Polynomial ℚ)} (hp : Ex e p) (m : ℕ) : Ex (m * e) (p ^ m) := by
  induction m with
  | zero =>
    intro n k h
    rw [pow_zero, Polynomial.coeff_one] at h
    split_ifs at h with hn
    · subst hn; rw [Polynomial.coeff_one] at h; split_ifs at h with hk
      · subst hk; simp
      · simp at h
    · simp at h
  | succ m ih =>
    rw [pow_succ]
    have := Ex_mul ih hp
    refine Ex_mono (le_of_eq ?_) this
    push_cast; ring

theorem Ex_X : Ex 1 (Polynomial.X : Polynomial (Polynomial ℚ)) := by
  intro n k h
  rw [Polynomial.coeff_X] at h
  split_ifs at h with hn
  · subst hn; rw [Polynomial.coeff_one] at h; split_ifs at h with hk
    · subst hk; simp
    · simp at h
  · simp at h

theorem Ex_C (c : Polynomial ℚ) : Ex (-(c.natDegree : ℤ)) (Polynomial.C c) := by
  intro n k h
  rw [Polynomial.coeff_C] at h
  split_ifs at h with hn
  · subst hn
    have := Polynomial.le_natDegree_of_ne_zero h
    simp; omega
  · simp at h

theorem Ex_integ {e : ℤ} {p : Polynomial (Polynomial ℚ)} (hp : Ex e p) : Ex (e + 1) (integ p) := by
  intro n k h
  rcases n with _ | n
  · rw [integ_coeff_zero] at h; simp at h
  · rw [integ_coeff_succ, Polynomial.coeff_C_mul] at h
    have := hp n k (right_ne_zero_of_mul h)
    push_cast; omega

theorem Ex_comp {e : ℤ} {q S : Polynomial (Polynomial ℚ)} (hq : Ex e q) (hS : Ex 1 S) :
    Ex e (q.comp S) := by
  rw [Polynomial.comp_eq_sum_left, Polynomial.sum_def]
  apply Ex_sum
  intro n hn
  have hqn : q.coeff n ≠ 0 := Polynomial.mem_support_iff.mp hn
  have hb := hq n (q.coeff n).natDegree (by
    rw [Polynomial.coeff_natDegree]; exact Polynomial.leadingCoeff_ne_zero.mpr hqn)
  have := Ex_mul (Ex_C (q.coeff n)) (Ex_pow hS n)
  refine Ex_mono ?_ this
  push_cast; omega

theorem Ex_iter (i : ℕ) : Ex 2 (iter i - Polynomial.X) := by
  induction i with
  | zero => simp [iter, Ex_zero]
  | succ i ih =>
    have hA : Ex 1 (iter i) := by
      have := Ex_add (Ex_mono (by norm_num) ih) Ex_X
      simpa using this
    have hS : Ex 1 (Polynomial.C Polynomial.X * iter i + Polynomial.C (1 - Polynomial.X) * Polynomial.X) := by
      have e : (Polynomial.C Polynomial.X * iter i + Polynomial.C (1 - Polynomial.X) * Polynomial.X :
          Polynomial (Polynomial ℚ)) = Polynomial.X + Polynomial.C Polynomial.X * (iter i - Polynomial.X) := by
        rw [map_sub, map_one]; ring
      rw [e]
      refine Ex_add Ex_X ?_
      have := Ex_mul (Ex_C Polynomial.X) ih
      refine Ex_mono ?_ this
      rw [Polynomial.natDegree_X]; norm_num
    have hG : Ex 2 (integ (iter i)) := by
      have e : iter i = (iter i - Polynomial.X) + Polynomial.X := by ring
      rw [e, integ_add]
      refine Ex_add (Ex_mono (by norm_num) (Ex_integ ih)) ?_
      simpa using Ex_integ Ex_X
    show Ex 2 (Polynomial.X + (integ (iter i)).comp _ - Polynomial.X)
    rw [add_sub_cancel_left]
    exact Ex_comp hG hS

theorem L1_support (n k : ℕ) (h : n ≤ k) : a n k = 0 := by
  unfold a
  have e : iter n = (iter n - Polynomial.X) + Polynomial.X := by ring
  rw [e, Polynomial.coeff_add, Polynomial.coeff_add]
  have h1 : ((iter n - Polynomial.X).coeff n).coeff k = 0 := by
    by_contra hne
    have := Ex_iter n n k hne
    omega
  rw [h1, zero_add, Polynomial.coeff_X]
  split_ifs with h1n
  · subst h1n; rw [Polynomial.coeff_one, if_neg (by omega)]
  · simp

/-- The swap `Q[y][x] → (Q[[x]])[y]`. -/
def Φ : Polynomial (Polynomial ℚ) →+* Polynomial (PowerSeries ℚ) :=
  Polynomial.eval₂RingHom (Polynomial.mapRingHom (algebraMap ℚ (PowerSeries ℚ)))
    (Polynomial.C PowerSeries.X)

theorem Φ_coeff (p : Polynomial (Polynomial ℚ)) (n k : ℕ) :
    PowerSeries.coeff n ((Φ p).coeff k) = (p.coeff n).coeff k := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp [hp, hq]
  | monomial m c =>
    simp only [Φ, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_monomial,
      Polynomial.coe_mapRingHom, ← Polynomial.C_pow, Polynomial.coeff_mul_C,
      Polynomial.coeff_map, Polynomial.coeff_monomial]
    rw [PowerSeries.coeff_mul_X_pow']
    by_cases h : m = n
    · subst h; simp
    · rw [if_neg h, Polynomial.coeff_zero]
      split_ifs with h1
      · simp [PowerSeries.coeff_C]; omega
      · rfl

theorem Φ_CX : Φ (Polynomial.C Polynomial.X) = Polynomial.X := by
  simp [Φ]

theorem Φ_X : Φ Polynomial.X = Polynomial.C PowerSeries.X := by
  simp [Φ]

theorem coeff_iter_deriv (m n : ℕ) (f : PowerSeries ℚ) :
    PowerSeries.coeff n ((⇑(PowerSeries.derivative ℚ))^[m] f) =
      ((Nat.factorial (n + m) : ℚ) / Nat.factorial n) * PowerSeries.coeff (n + m) f := by
  induction m generalizing n with
  | zero =>
    have : (Nat.factorial n : ℚ) ≠ 0 := by positivity
    simp [div_self this]
  | succ m ih =>
    rw [Function.iterate_succ_apply', PowerSeries.coeff_derivative, ih]
    rw [show n + 1 + m = n + (m + 1) by omega]
    have h1 : (Nat.factorial (n + (m + 1)) : ℚ) = Nat.factorial (n + m) * (n + m + 1 : ℕ) := by
      rw [show n + (m + 1) = (n + m) + 1 by omega, Nat.factorial_succ]; push_cast; ring
    have h2 : (Nat.factorial (n + 1) : ℚ) = Nat.factorial n * (n + 1 : ℕ) := by
      rw [Nat.factorial_succ]; push_cast; ring
    rw [h1, h2]
    have : (Nat.factorial n : ℚ) ≠ 0 := by positivity
    field_simp
    push_cast; ring

theorem coeff_hdPS (m n : ℕ) (f : PowerSeries ℚ) :
    PowerSeries.coeff n (hdPS m f) = ((n + m).choose m : ℚ) * PowerSeries.coeff (n + m) f := by
  rw [hdPS, map_smul, coeff_iter_deriv, smul_eq_mul]
  rw [Nat.cast_choose ℚ (by omega : m ≤ n + m), show n + m - m = n by omega]
  have : (Nat.factorial n : ℚ) ≠ 0 := by positivity
  have : (Nat.factorial m : ℚ) ≠ 0 := by positivity
  field_simp

theorem Φ_hasse (m : ℕ) (p : Polynomial (Polynomial ℚ)) (j : ℕ) :
    (Φ (Polynomial.hasseDeriv m p)).coeff j = hdPS m ((Φ p).coeff j) := by
  ext n
  rw [Φ_coeff, coeff_hdPS, Φ_coeff, Polynomial.hasseDeriv_coeff, ← Polynomial.C_eq_natCast,
    Polynomial.coeff_C_mul]

theorem Φ_integ (p : Polynomial (Polynomial ℚ)) (j : ℕ) :
    (Φ (integ p)).coeff j = integPS ((Φ p).coeff j) := by
  ext n
  rw [Φ_coeff, integPS, PowerSeries.coeff_mk]
  rcases n with _ | n
  · simp [integ_coeff_zero]
  · rw [integ_coeff_succ, Polynomial.coeff_C_mul, Φ_coeff]
    simp; ring

theorem hdPS_integ (m : ℕ) (hm : 1 ≤ m) (f : PowerSeries ℚ) :
    hdPS m (integPS f) = ((m : ℚ)⁻¹) • hdPS (m - 1) f := by
  obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  ext n
  rw [coeff_hdPS, map_smul, coeff_hdPS, smul_eq_mul, integPS, PowerSeries.coeff_mk,
    if_neg (by omega), show n + (m + 1) - 1 = n + (m + 1 - 1) by omega]
  have h := Nat.add_one_mul_choose_eq (n + m) m
  have h' : ((n + m + 1 : ℕ) : ℚ) * ((n + m).choose m : ℚ) = ((n + m + 1).choose (m + 1) : ℚ) * (m + 1 : ℕ) := by
    exact_mod_cast h
  rw [show n + (m + 1) = n + m + 1 by omega, show m + 1 - 1 = m by omega]
  have hn : ((n + m + 1 : ℕ) : ℚ) ≠ 0 := by positivity
  have hm' : ((m + 1 : ℕ) : ℚ) ≠ 0 := by positivity
  push_cast at h' hn hm' ⊢
  field_simp
  linear_combination (-PowerSeries.coeff (n + m) f) * h'

theorem hdPS_zero (m : ℕ) : hdPS m 0 = 0 := by
  rw [hdPS, Function.iterate_fixed (map_zero _), smul_zero]

def polyOf (c : ℕ → PowerSeries ℚ) (J : ℕ) : Polynomial (PowerSeries ℚ) :=
  ∑ j ∈ Finset.range J, Polynomial.C (c j) * Polynomial.X ^ j

def ExprF (c : ℕ → PowerSeries ℚ) (M J : ℕ) : Polynomial (PowerSeries ℚ) :=
  ∑ m ∈ Finset.Icc 1 M,
    Polynomial.C (((m : ℚ)⁻¹) • (1 : PowerSeries ℚ)) * Polynomial.X ^ m *
      polyOf (fun j => hdPS (m - 1) (c j)) J * (polyOf c J - Polynomial.C PowerSeries.X) ^ m

theorem Rfam_eq (c : ℕ → PowerSeries ℚ) (k : ℕ) : Rfam c k = (ExprF c k k).coeff k := rfl

theorem polyOf_dvd (c : ℕ → PowerSeries ℚ) (k J : ℕ) (hJ : k ≤ J) :
    (Polynomial.X : Polynomial (PowerSeries ℚ)) ^ k ∣ polyOf c J - polyOf c k := by
  unfold polyOf
  rw [← Finset.sum_range_add_sum_Ico _ hJ, add_sub_cancel_left]
  apply Finset.dvd_sum
  intro j hj
  simp at hj
  exact Dvd.dvd.mul_left (pow_dvd_pow _ hj.1) _

theorem ExprF_trunc (c : ℕ → PowerSeries ℚ) (k M J : ℕ) (hM : k ≤ M) (hJ : k ≤ J) :
    (ExprF c M J).coeff k = (ExprF c k k).coeff k := by
  have hX : ∀ m, 1 ≤ m → m ≤ k →
      (Polynomial.X : Polynomial (PowerSeries ℚ)) ^ (k + 1) ∣
        Polynomial.C (((m : ℚ)⁻¹) • (1 : PowerSeries ℚ)) * Polynomial.X ^ m *
          polyOf (fun j => hdPS (m - 1) (c j)) J * (polyOf c J - Polynomial.C PowerSeries.X) ^ m -
        Polynomial.C (((m : ℚ)⁻¹) • (1 : PowerSeries ℚ)) * Polynomial.X ^ m *
          polyOf (fun j => hdPS (m - 1) (c j)) k * (polyOf c k - Polynomial.C PowerSeries.X) ^ m := by
    intro m hm1 hmk
    set P := polyOf (fun j => hdPS (m - 1) (c j)) J
    set P0 := polyOf (fun j => hdPS (m - 1) (c j)) k
    set Q := polyOf c J - Polynomial.C PowerSeries.X
    set Q0 := polyOf c k - Polynomial.C PowerSeries.X
    have h1 : (Polynomial.X : Polynomial (PowerSeries ℚ)) ^ k ∣ P - P0 := polyOf_dvd _ k J hJ
    have h2 : (Polynomial.X : Polynomial (PowerSeries ℚ)) ^ k ∣ Q ^ m - Q0 ^ m := by
      refine (Dvd.dvd.trans ?_ (sub_dvd_pow_sub_pow Q Q0 m))
      have : Q - Q0 = polyOf c J - polyOf c k := by simp only [Q, Q0]; ring
      rw [this]; exact polyOf_dvd c k J hJ
    have e : Polynomial.C (((m : ℚ)⁻¹) • (1 : PowerSeries ℚ)) * Polynomial.X ^ m * P * Q ^ m -
        Polynomial.C (((m : ℚ)⁻¹) • (1 : PowerSeries ℚ)) * Polynomial.X ^ m * P0 * Q0 ^ m =
        Polynomial.C (((m : ℚ)⁻¹) • (1 : PowerSeries ℚ)) * Polynomial.X ^ m *
          ((P - P0) * Q ^ m + P0 * (Q ^ m - Q0 ^ m)) := by ring
    rw [e]
    have hk : (Polynomial.X : Polynomial (PowerSeries ℚ)) ^ (k + 1) ∣ Polynomial.X ^ m * Polynomial.X ^ k := by
      rw [← pow_add]; exact pow_dvd_pow _ (by omega)
    have hin : (Polynomial.X : Polynomial (PowerSeries ℚ)) ^ k ∣ (P - P0) * Q ^ m + P0 * (Q ^ m - Q0 ^ m) :=
      dvd_add (Dvd.dvd.mul_right h1 _) (Dvd.dvd.mul_left h2 _)
    have h3 := hk.trans (mul_dvd_mul_left (Polynomial.X ^ m) hin)
    rw [mul_assoc]
    exact Dvd.dvd.mul_left h3 _
  set T : ℕ → ℕ → Polynomial (PowerSeries ℚ) := fun m J =>
    Polynomial.C (((m : ℚ)⁻¹) • (1 : PowerSeries ℚ)) * Polynomial.X ^ m *
      polyOf (fun j => hdPS (m - 1) (c j)) J * (polyOf c J - Polynomial.C PowerSeries.X) ^ m with hT
  have hsplit : ExprF c k k = ∑ m ∈ Finset.Icc 1 M, if m ≤ k then T m k else 0 := by
    rw [← Finset.sum_filter]
    have : (Finset.Icc 1 M).filter (fun m => m ≤ k) = Finset.Icc 1 k := by
      ext m; simp; omega
    rw [this]; rfl
  have hdiff : (Polynomial.X : Polynomial (PowerSeries ℚ)) ^ (k + 1) ∣ ExprF c M J - ExprF c k k := by
    rw [hsplit, show ExprF c M J = ∑ m ∈ Finset.Icc 1 M, T m J from rfl, ← Finset.sum_sub_distrib]
    apply Finset.dvd_sum
    intro m hm
    simp at hm
    split_ifs with hmk
    · exact hX m hm.1 hmk
    · rw [sub_zero]
      have : (Polynomial.X : Polynomial (PowerSeries ℚ)) ^ (k + 1) ∣ Polynomial.X ^ m :=
        pow_dvd_pow _ (by omega)
      simp only [hT]
      rw [mul_comm (Polynomial.C _) (Polynomial.X ^ m), mul_assoc, mul_assoc]
      exact Dvd.dvd.mul_right this _
  rw [Polynomial.X_pow_dvd_iff] at hdiff
  have := hdiff k (by omega)
  rw [Polynomial.coeff_sub, sub_eq_zero] at this
  exact this


theorem map_polyOf {S : Type*} [CommRing S] (π : PowerSeries ℚ →+* S) (d : ℕ → PowerSeries ℚ) (J : ℕ) :
    (polyOf d J).map π = ∑ j ∈ Finset.range J, Polynomial.C (π (d j)) * Polynomial.X ^ j := by
  simp [polyOf, Polynomial.map_sum]

theorem map_ExprF {S : Type*} [CommRing S] (π : PowerSeries ℚ →+* S) (c : ℕ → PowerSeries ℚ) (M J : ℕ) :
    (ExprF c M J).map π = ∑ m ∈ Finset.Icc 1 M,
      Polynomial.C (π (((m : ℚ)⁻¹) • (1 : PowerSeries ℚ))) * Polynomial.X ^ m *
        (polyOf (fun j => hdPS (m - 1) (c j)) J).map π *
          ((polyOf c J).map π - Polynomial.C (π PowerSeries.X)) ^ m := by
  simp [ExprF, Polynomial.map_sum]

theorem ExprF_agree (c c' : ℕ → PowerSeries ℚ) (k n : ℕ)
    (h : ∀ j < k, ∀ n' ≤ n + k, PowerSeries.coeff n' (c j) = PowerSeries.coeff n' (c' j)) :
    PowerSeries.coeff n ((ExprF c k k).coeff k) = PowerSeries.coeff n ((ExprF c' k k).coeff k) := by
  obtain ⟨I, hI⟩ : ∃ I : Ideal (PowerSeries ℚ), I = Ideal.span {PowerSeries.X ^ (n + 1)} := ⟨_, rfl⟩
  obtain ⟨π, hπ⟩ : ∃ π : PowerSeries ℚ →+* PowerSeries ℚ ⧸ I, π = Ideal.Quotient.mk I := ⟨_, rfl⟩
  have key : ∀ f g : PowerSeries ℚ, (∀ n' ≤ n, PowerSeries.coeff n' f = PowerSeries.coeff n' g) →
      π f = π g := by
    intro f g hfg
    rw [hπ]
    apply Ideal.Quotient.eq.mpr
    rw [hI, Ideal.mem_span_singleton, PowerSeries.X_pow_dvd_iff]
    intro m hm
    rw [map_sub, hfg m (by omega), sub_self]
  have back : ∀ f g : PowerSeries ℚ, π f = π g → PowerSeries.coeff n f = PowerSeries.coeff n g := by
    intro f g hfg
    rw [hπ] at hfg
    have := Ideal.Quotient.eq.mp hfg
    rw [hI, Ideal.mem_span_singleton, PowerSeries.X_pow_dvd_iff] at this
    have := this n (by omega)
    rw [map_sub, sub_eq_zero] at this
    exact this
  have hc : ∀ j ∈ Finset.range k, π (c j) = π (c' j) :=
    fun j hj => key _ _ (fun n' hn' => h j (Finset.mem_range.mp hj) n' (by omega))
  have hhd : ∀ m ∈ Finset.Icc 1 k, ∀ j ∈ Finset.range k,
      π (hdPS (m - 1) (c j)) = π (hdPS (m - 1) (c' j)) := by
    intro m hm j hj
    simp at hm
    apply key
    intro n' hn'
    rw [coeff_hdPS, coeff_hdPS, h j (Finset.mem_range.mp hj) _ (by omega)]
  have hmap : (ExprF c k k).map π = (ExprF c' k k).map π := by
    rw [map_ExprF, map_ExprF]
    refine Finset.sum_congr rfl (fun m hm => ?_)
    have e1 : (polyOf (fun j => hdPS (m - 1) (c j)) k).map π =
        (polyOf (fun j => hdPS (m - 1) (c' j)) k).map π := by
      rw [map_polyOf, map_polyOf]
      exact Finset.sum_congr rfl (fun j hj => by rw [hhd m hm j hj])
    have e2 : (polyOf c k).map π = (polyOf c' k).map π := by
      rw [map_polyOf, map_polyOf]
      exact Finset.sum_congr rfl (fun j hj => by rw [hc j hj])
    rw [e1, e2]
  have := congrArg (fun P => P.coeff k) hmap
  simp only [Polynomial.coeff_map] at this
  exact back _ _ this

theorem polyOf_of_natDegree (p : Polynomial (PowerSeries ℚ)) (J : ℕ) (hJ : p.natDegree < J) :
    p = polyOf (fun j => p.coeff j) J := by
  unfold polyOf
  conv_lhs => rw [p.as_sum_range' J hJ]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [Polynomial.C_mul_X_pow_eq_monomial]

theorem coeff_polyOf (d : ℕ → PowerSeries ℚ) (J j : ℕ) :
    (polyOf d J).coeff j = if j < J then d j else 0 := by
  unfold polyOf
  rw [Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul_X_pow]
  split_ifs with hj
  · rw [Finset.sum_eq_single j]
    · simp
    · intro b _ hb; rw [if_neg (Ne.symm hb)]
    · intro h; exact absurd (Finset.mem_range.mpr hj) h
  · apply Finset.sum_eq_zero
    intro b hb
    rw [if_neg]
    intro h; rw [h] at hj; exact hj (Finset.mem_range.mp hb)

theorem coeff_integPS (f : PowerSeries ℚ) (n : ℕ) :
    PowerSeries.coeff n (integPS f) = if n = 0 then 0 else PowerSeries.coeff (n - 1) f / n := by
  simp [integPS]

theorem L3c_column (k : ℕ) :
    col k = (if k = 0 then PowerSeries.X else 0) + integPS (col k) + Rfam col k := by
  ext n
  set i := n + k with hi
  set c : ℕ → PowerSeries ℚ := fun j => (Φ (iter i)).coeff j with hc
  have hagree : ∀ j, ∀ n' ≤ i, PowerSeries.coeff n' (c j) = PowerSeries.coeff n' (col j) := by
    intro j n' hn'
    simp only [hc, Φ_coeff, col, a, PowerSeries.coeff_mk, L2_stable i n' hn']
  set N := max k (integ (iter i)).natDegree with hN
  set J := max k ((Φ (iter i)).natDegree + 1) with hJ
  have hL3b := L3b_iter_taylor i N (le_max_right _ _)
  have hA : Φ (iter i) = polyOf c J := polyOf_of_natDegree _ J (by omega)
  have hHD : ∀ m ∈ Finset.Icc 1 N, Φ (Polynomial.hasseDeriv m (integ (iter i))) =
      Polynomial.C (((m : ℚ)⁻¹) • (1 : PowerSeries ℚ)) * polyOf (fun j => hdPS (m - 1) (c j)) J := by
    intro m hm
    simp at hm
    ext1 j
    rw [Φ_hasse, Φ_integ, hdPS_integ m hm.1, Polynomial.coeff_C_mul, coeff_polyOf, smul_one_mul]
    split_ifs with hjJ
    · rfl
    · have : (Φ (iter i)).coeff j = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
      rw [this, hdPS_zero, smul_zero]
  have hE : Φ (∑ m ∈ Finset.Icc 1 N, Polynomial.hasseDeriv m (integ (iter i)) *
      (Polynomial.C Polynomial.X * (iter i - Polynomial.X)) ^ m) = ExprF c N J := by
    rw [map_sum, ExprF]
    refine Finset.sum_congr rfl (fun m hm => ?_)
    rw [map_mul, map_pow, map_mul, map_sub, Φ_CX, Φ_X, hHD m hm, hA, mul_pow]
    ring
  have e := congrArg (fun p => PowerSeries.coeff n ((Φ p).coeff k)) hL3b
  rw [Φ_coeff, L2_stable (i + 1) n (by omega), map_add, map_add, hE, Φ_X,
    Polynomial.coeff_add, Polynomial.coeff_add, map_add, map_add, Φ_integ, Polynomial.coeff_C,
    ExprF_trunc c k N J (le_max_left _ _) (le_max_left _ _),
    ExprF_agree c col k n (fun j _ n' hn' => hagree j n' (by omega))] at e
  rw [map_add, map_add, Rfam_eq]
  have hl : PowerSeries.coeff n (col k) = (((iter n).coeff n).coeff k) := by
    simp [col, a]
  rw [hl, e]
  congr 1
  congr 1
  rw [coeff_integPS, coeff_integPS]
  split_ifs with hn0
  · rfl
  · rw [hagree k (n - 1) (by omega)]

theorem L3d_deriv_integ (f : PowerSeries ℚ) : PowerSeries.derivative ℚ (integPS f) = f := by
  ext n
  rw [PowerSeries.coeff_derivative, coeff_integPS, if_neg (Nat.succ_ne_zero n), Nat.add_sub_cancel]
  push_cast
  field_simp

theorem L3_ode (k : ℕ) :
    PowerSeries.derivative ℚ (col k) =
        PowerSeries.C (if k = 0 then (1 : ℚ) else 0) + col k +
          PowerSeries.derivative ℚ (Rfam col k) ∧
      PowerSeries.constantCoeff (col k) = 0 := by
  constructor
  · conv_lhs => rw [L3c_column k]
    rw [map_add, map_add, L3d_deriv_integ]
    congr 2
    split_ifs
    · rw [PowerSeries.derivative_X, map_one]
    · rw [map_zero, map_zero]
  · rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]
    simp only [col, PowerSeries.coeff_mk]
    exact L1_support 0 k (Nat.zero_le k)

theorem L4_unique (c : ℚ) (f g h : PowerSeries ℚ)
    (hf : PowerSeries.derivative ℚ f = PowerSeries.C c + f + PowerSeries.derivative ℚ h)
    (hg : PowerSeries.derivative ℚ g = PowerSeries.C c + g + PowerSeries.derivative ℚ h)
    (hf0 : PowerSeries.constantCoeff f = 0) (hg0 : PowerSeries.constantCoeff g = 0) : f = g := by
  have hd : PowerSeries.derivative ℚ (f - g) = f - g := by
    rw [map_sub, hf, hg]; ring
  have key : ∀ n, PowerSeries.coeff n (f - g) = 0 := by
    intro n
    induction n with
    | zero => rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, map_sub, hf0, hg0, sub_zero]
    | succ n ih =>
      have e := congrArg (PowerSeries.coeff n) hd
      rw [PowerSeries.coeff_derivative, ih] at e
      have hn : ((n : ℚ) + 1) ≠ 0 := by positivity
      exact (mul_eq_zero.mp e).resolve_right hn
  exact sub_eq_zero.mp (PowerSeries.ext (fun n => by rw [key n, map_zero]))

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

namespace Const
open Polynomial

/-- The `z^0` part of `δ p` is the `x`-derivative of the `z^0` part of `p`. -/
theorem coeff_zero_δ (p : F) : (δ p).coeff 0 = derivative (p.coeff 0) := by
  unfold δ
  rw [Polynomial.sum_def, finsetSum_coeff]
  simp only [coeff_monomial]
  by_cases h : (0 : ℕ) ∈ p.support
  · rw [Finset.sum_eq_single 0]
    · simp
    · intro b _ hb; rw [if_neg hb]
    · intro h'; exact absurd h h'
  · rw [Finset.sum_eq_zero]
    · rw [Polynomial.notMem_support_iff.mp h]; simp
    · intro b hb; rw [if_neg]; rintro rfl; exact h hb

theorem coeff_zero_iterate_δ (m : ℕ) (p : F) :
    (δ^[m] p).coeff 0 = derivative^[m] (p.coeff 0) := by
  induction m generalizing p with
  | zero => rfl
  | succ m ih => rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ih, coeff_zero_δ]

theorem coeff_zero_hdF (m : ℕ) (p : F) :
    (hdF m p).coeff 0 = C ((Nat.factorial m : ℚ)⁻¹) * derivative^[m] (p.coeff 0) := by
  unfold hdF
  rw [coeff_C_mul, coeff_zero_iterate_δ]

theorem coeff_zero_Rform_eq (β : ℕ → F) (k : ℕ) :
    (Rform β k).coeff 0 =
      (∑ m ∈ Finset.Icc 1 k,
        C (C ((m : ℚ)⁻¹)) * X ^ m *
          (∑ j ∈ Finset.range k, C ((hdF (m - 1) (β j)).coeff 0) * X ^ j) *
          ((∑ j ∈ Finset.range k, C ((β j).coeff 0) * X ^ j) - C X) ^ m).coeff k := by
  unfold Rform
  rw [← Polynomial.constantCoeff_apply, ← Polynomial.coeff_map]
  congr 1
  simp [Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_sub,
    Polynomial.constantCoeff_apply]


theorem coeff_geom (k a : ℕ) :
    (∑ j ∈ Finset.range k, (X : Polynomial (Polynomial ℚ)) ^ j).coeff a = if a < k then 1 else 0 := by
  rw [finsetSum_coeff]
  simp only [coeff_X_pow]
  rw [Finset.sum_ite_eq]
  simp [Finset.mem_range]

theorem coeff_geom_sq (k : ℕ) :
    ((∑ j ∈ Finset.range (k + 1), (X : Polynomial (Polynomial ℚ)) ^ j) ^ 2).coeff k = (k + 1 : ℕ) := by
  rw [pow_two, coeff_mul]
  rw [Finset.sum_congr rfl (fun x hx => by
    rw [coeff_geom, coeff_geom, if_pos (by have := Finset.HasAntidiagonal.mem_antidiagonal.mp hx; omega),
      if_pos (by have := Finset.HasAntidiagonal.mem_antidiagonal.mp hx; omega), mul_one])]
  rw [Finset.sum_const, Finset.Nat.card_antidiagonal, nsmul_eq_mul, mul_one]

/-- The `z^0` part of the right-hand side, once all lower columns have `z^0` part `-1`:
it is `k + x` for `k ≥ 1` and `0` for `k = 0`. -/
theorem coeff_zero_Rform (β : ℕ → F) (k : ℕ) (hβ : ∀ j < k, (β j).coeff 0 = -1) :
    (Rform β k).coeff 0 = if k = 0 then 0 else C (k : ℚ) + X := by
  rw [coeff_zero_Rform_eq]
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  rw [if_neg (by omega)]
  obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  have hb : ∀ j ∈ Finset.range (k + 1), C ((β j).coeff 0) * (X : Polynomial (Polynomial ℚ)) ^ j =
      -(X ^ j) := by
    intro j hj; rw [hβ j (Finset.mem_range.mp hj)]; rw [map_neg, map_one]; ring
  have hd : ∀ m ∈ Finset.Icc 1 (k + 1), ∀ j ∈ Finset.range (k + 1),
      C ((hdF (m - 1) (β j)).coeff 0) * (X : Polynomial (Polynomial ℚ)) ^ j =
        if m = 1 then -(X ^ j) else 0 := by
    intro m hm j hj
    rw [coeff_zero_hdF, hβ j (Finset.mem_range.mp hj)]
    split_ifs with h1
    · subst h1; simp only [Nat.sub_self, Function.iterate_zero, id, Nat.factorial_zero,
        Nat.cast_one, inv_one, map_one, one_mul, map_neg]; ring
    · obtain ⟨r, hr⟩ : ∃ r, m - 1 = r + 1 := ⟨m - 2, by have := Finset.mem_Icc.mp hm; omega⟩
      rw [hr, Function.iterate_succ_apply, derivative_neg, derivative_one, neg_zero,
        iterate_derivative_zero]
      simp
  rw [Finset.sum_eq_single 1]
  · rw [Finset.sum_congr rfl (hd 1 (by simp)), Finset.sum_congr rfl hb]
    simp only [if_true, Finset.sum_neg_distrib, pow_one]
    set G := ∑ j ∈ Finset.range (k + 1), (X : Polynomial (Polynomial ℚ)) ^ j with hG
    have e : C (C ((1 : ℕ) : ℚ)⁻¹) * X * -G * (-G - C X) = X * (G ^ 2 + C X * G) := by
      simp; ring
    rw [e, coeff_X_mul, coeff_add, coeff_C_mul, coeff_geom_sq, hG, coeff_geom, if_pos (by omega)]
    rw [show (C ((((k + 1 : ℕ)) : ℚ)) : Polynomial ℚ) = ((k + 1 : ℕ) : Polynomial ℚ) by simp]
    push_cast; ring
  · intro m hm hm1
    rw [Finset.sum_congr rfl (hd m hm)]
    simp [hm1]
  · intro h; simp at h

/-- The `x`-derivative of the `z^0` part of the right-hand side is `[k ≥ 1]` (third part of L10). -/
theorem derivative_coeff_zero_Rform (β : ℕ → F) (k : ℕ) (hβ : ∀ j < k, (β j).coeff 0 = -1) :
    derivative ((Rform β k).coeff 0) = C (if k = 0 then (0 : ℚ) else 1) := by
  rw [coeff_zero_Rform β k hβ]
  split_ifs <;> simp

/-- A polynomial `p` with `p' = p + 1` is `-1` (unique polynomial solution). -/
theorem eq_neg_one_of_derivative {p : Polynomial ℚ} (h : derivative p = p + 1) : p = -1 := by
  have hq : derivative (p + 1) = p + 1 := by rw [derivative_add, derivative_one, add_zero, h]
  set q := p + 1 with hqdef
  have hq0 : q = 0 := by
    by_contra hne
    by_cases hd : q.natDegree = 0
    · have hc : q = C (q.coeff 0) := eq_C_of_natDegree_eq_zero hd
      rw [hc, derivative_C] at hq
      exact hne (hc.trans hq.symm)
    · have h1 := natDegree_derivative_lt (p := q) hd
      rw [hq] at h1
      exact lt_irrefl _ h1
  linear_combination hq0

/-- The constant part of the solver (part of L11): if `δ α = c + α + δ ρ` and the `z^0` part of `ρ`
has derivative `1 - c`, then the `z^0` part of `α` is exactly `-1`. -/
theorem coeff_zero_of_ode (c : ℚ) (α ρ : F) (hpoly : derivative (ρ.coeff 0) = C (1 - c))
    (hα : δ α = C (C c) + α + δ ρ) : α.coeff 0 = -1 := by
  have h := congrArg (fun p : F => p.coeff 0) hα
  simp only [coeff_add, coeff_zero_δ, coeff_C_zero, hpoly] at h
  apply eq_neg_one_of_derivative
  rw [h]; simp; ring

end Const

/-! ### Helpers for L10: graded weights in the outer variable -/

theorem l10_bnd_add {w e : ℕ} {s t : Polynomial ℚ} (hs : s = 0 ∨ s.natDegree + e ≤ w)
    (ht : t = 0 ∨ t.natDegree + e ≤ w) : s + t = 0 ∨ (s + t).natDegree + e ≤ w := by
  rcases hs with rfl | hs
  · simpa using ht
  rcases ht with rfl | ht
  · simpa using Or.inr hs
  right
  have h := Polynomial.natDegree_add_le s t
  rcases le_total s.natDegree t.natDegree with hst | hst
  · rw [max_eq_right hst] at h; omega
  · rw [max_eq_left hst] at h; omega

theorem l10_bnd_mul {v w e f : ℕ} {s t : Polynomial ℚ} (hs : s = 0 ∨ s.natDegree + e ≤ v)
    (ht : t = 0 ∨ t.natDegree + f ≤ w) : s * t = 0 ∨ (s * t).natDegree + (e + f) ≤ v + w := by
  rcases hs with rfl | hs
  · left; simp
  rcases ht with rfl | ht
  · left; simp
  right
  have := Polynomial.natDegree_mul_le (p := s) (q := t)
  omega

theorem l10_bnd_Cmul {w e : ℕ} (r : ℚ) {s : Polynomial ℚ} (hs : s = 0 ∨ s.natDegree + e ≤ w) :
    Polynomial.C r * s = 0 ∨ (Polynomial.C r * s).natDegree + e ≤ w := by
  rcases hs with rfl | hs
  · left; simp
  right
  have := Polynomial.natDegree_C_mul_le r s
  omega

/-- Strict weight: weight `≤ w`, and the `z^0` part has weight `≤ w - 1`. -/
def St (w : ℕ) (p : F) : Prop := Wt w p ∧ (p.coeff 0 = 0 ∨ (p.coeff 0).natDegree + 1 ≤ w)

/-- The `z^1` part has weight `≤ w - 1`. -/
def Dbl (w : ℕ) (p : F) : Prop := p.coeff 1 = 0 ∨ (p.coeff 1).natDegree + 3 ≤ w

theorem St_zero (w : ℕ) : St w 0 := ⟨fun i => Or.inl (by simp), Or.inl (by simp)⟩

theorem Dbl_zero (w : ℕ) : Dbl w 0 := Or.inl (by simp)

theorem St_add (w : ℕ) (p q : F) (hp : St w p) (hq : St w q) : St w (p + q) :=
  ⟨L10c_wt_add w p q hp.1 hq.1, by rw [Polynomial.coeff_add]; exact l10_bnd_add hp.2 hq.2⟩

theorem Dbl_add (w : ℕ) (p q : F) (hp : Dbl w p) (hq : Dbl w q) : Dbl w (p + q) := by
  unfold Dbl; rw [Polynomial.coeff_add]; exact l10_bnd_add hp hq

theorem St_mul (v w : ℕ) (p q : F) (hp : St v p) (hq : St w q) : St (v + w) (p * q) := by
  refine ⟨L10a_wt_mul v w p q hp.1 hq.1, ?_⟩
  rw [Polynomial.mul_coeff_zero]
  rcases l10_bnd_mul hp.2 hq.2 with h | h
  · exact Or.inl h
  · right; omega

theorem Dbl_mul (v w : ℕ) (p q : F) (hp : St v p) (hq : St w q) : Dbl (v + w) (p * q) := by
  unfold Dbl
  have e : (p * q).coeff 1 = p.coeff 0 * q.coeff 1 + p.coeff 1 * q.coeff 0 := by
    rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_succ]; simp
  rw [e]
  apply l10_bnd_add
  · rcases l10_bnd_mul hp.2 (hq.1 1) with h | h
    · exact Or.inl h
    · right; omega
  · rcases l10_bnd_mul (hp.1 1) hq.2 with h | h
    · exact Or.inl h
    · right; omega

theorem St_Cmul (w : ℕ) (r : ℚ) (p : F) (hp : St w p) :
    St w (Polynomial.C (Polynomial.C r) * p) :=
  ⟨fun i => by rw [Polynomial.coeff_C_mul]; exact l10_bnd_Cmul r (hp.1 i),
    by rw [Polynomial.coeff_C_mul]; exact l10_bnd_Cmul r hp.2⟩

theorem Dbl_Cmul (w : ℕ) (r : ℚ) (p : F) (hp : Dbl w p) :
    Dbl w (Polynomial.C (Polynomial.C r) * p) := by
  unfold Dbl; rw [Polynomial.coeff_C_mul]; exact l10_bnd_Cmul r hp

theorem l10_iter_natDegree (m : ℕ) (q : Polynomial ℚ) :
    (Polynomial.derivative^[m] q).natDegree ≤ q.natDegree := by
  induction m generalizing q with
  | zero => exact le_rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply]
    exact (ih _).trans ((Polynomial.natDegree_derivative_le q).trans (Nat.sub_le _ _))

theorem Wt_iter_δ (w m : ℕ) (p : F) (hp : Wt w p) : Wt w (δ^[m] p) := by
  induction m generalizing p with
  | zero => exact hp
  | succ m ih => rw [Function.iterate_succ_apply]; exact ih _ (L10b_wt_δ w p hp)

theorem Good_Wt (j : ℕ) (b : F) (hb : Good j b) : Wt (2 * j + 2) b := by
  intro i
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · right; rw [hb.1, Polynomial.natDegree_neg, Polynomial.natDegree_one]; omega
  · exact hb.2 i hi

theorem St_hdF (j m : ℕ) (b : F) (hb : Good j b) : St (2 * j + 2) (hdF m b) := by
  refine ⟨fun i => ?_, ?_⟩
  · unfold hdF
    rw [Polynomial.coeff_C_mul]
    exact l10_bnd_Cmul _ (Wt_iter_δ _ _ _ (Good_Wt j b hb) i)
  · rw [Const.coeff_zero_hdF, hb.1]
    right
    have h1 := Polynomial.natDegree_C_mul_le ((Nat.factorial m : ℚ)⁻¹)
      (Polynomial.derivative^[m] (-1 : Polynomial ℚ))
    have h2 := l10_iter_natDegree m (-1 : Polynomial ℚ)
    rw [Polynomial.natDegree_neg, Polynomial.natDegree_one] at h2
    omega

/-- Graded weight on `F[Y]`: the `Y^j` coefficient has weight class `P (2 j + c)`. -/
def YW (P : ℕ → F → Prop) (c : ℕ) (G : Polynomial F) : Prop := ∀ j, P (2 * j + c) (G.coeff j)

theorem YW_mul (P Q R : ℕ → F → Prop) (hR0 : ∀ w, R w 0)
    (hRadd : ∀ w p q, R w p → R w q → R w (p + q))
    (hmul : ∀ v w p q, P v p → Q w q → R (v + w) (p * q))
    (c d : ℕ) (G H : Polynomial F) (hG : YW P c G) (hH : YW Q d H) : YW R (c + d) (G * H) := by
  intro j
  rw [Polynomial.coeff_mul]
  refine Finset.sum_induction _ (R (2 * j + (c + d))) (fun a b ha hb => hRadd _ _ _ ha hb)
    (hR0 _) ?_
  intro x hx
  have hxi := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
  have e : 2 * x.1 + c + (2 * x.2 + d) = 2 * j + (c + d) := by omega
  rw [← e]
  exact hmul _ _ _ _ (hG x.1) (hH x.2)

theorem coeffF_sum (g : ℕ → F) (k i : ℕ) :
    (∑ j ∈ Finset.range k, Polynomial.C (g j) * Polynomial.X ^ j).coeff i =
      if i < k then g i else 0 := by
  rw [Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul_X_pow]
  split_ifs with hi
  · rw [Finset.sum_eq_single i]
    · simp
    · intro b _ hb; rw [if_neg (Ne.symm hb)]
    · intro h; exact absurd (Finset.mem_range.mpr hi) h
  · apply Finset.sum_eq_zero
    intro b hb
    rw [if_neg]
    intro h; rw [h] at hi; exact hi (Finset.mem_range.mp hb)

theorem YW_H (β : ℕ → F) (k m : ℕ) (hβ : ∀ j < k, Good j (β j)) :
    YW St 2 (∑ j ∈ Finset.range k, Polynomial.C (hdF m (β j)) * Polynomial.X ^ j) := by
  intro j
  rw [coeffF_sum]
  split_ifs with h
  · exact St_hdF j m _ (hβ j h)
  · exact St_zero _

theorem YW_B (β : ℕ → F) (k : ℕ) (hk : 1 ≤ k) (hβ : ∀ j < k, Good j (β j)) :
    YW St 2 ((∑ j ∈ Finset.range k, Polynomial.C (β j) * Polynomial.X ^ j) -
      Polynomial.C (Polynomial.C Polynomial.X)) := by
  intro i
  rw [Polynomial.coeff_sub, coeffF_sum, Polynomial.coeff_C]
  have hX : ((-1 : Polynomial ℚ) - Polynomial.X).natDegree ≤ 1 := by
    have := Polynomial.natDegree_sub_le (-1 : Polynomial ℚ) Polynomial.X
    rw [Polynomial.natDegree_neg, Polynomial.natDegree_one, Polynomial.natDegree_X] at this
    omega
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · rw [if_pos (by omega), if_pos rfl]
    have hb := hβ 0 (by omega)
    refine ⟨fun l => ?_, ?_⟩
    · rw [Polynomial.coeff_sub, Polynomial.coeff_C]
      rcases Nat.eq_zero_or_pos l with rfl | hl
      · rw [if_pos rfl, hb.1]; right; omega
      · rw [if_neg (by omega), sub_zero]; exact hb.2 l hl
    · rw [Polynomial.coeff_sub, Polynomial.coeff_C, if_pos rfl, hb.1]; right; omega
  · rw [if_neg (show ¬ (i = 0) by omega), sub_zero]
    split_ifs with hik
    · have hb := hβ i hik
      refine ⟨Good_Wt i _ hb, ?_⟩
      rw [hb.1, Polynomial.natDegree_neg, Polynomial.natDegree_one]; right; omega
    · exact St_zero _

theorem YW_pow (G : Polynomial F) (hG : YW St 2 G) (m : ℕ) :
    YW St (2 * (m + 1)) (G ^ (m + 1)) := by
  induction m with
  | zero => simpa using hG
  | succ m ih =>
    have := YW_mul St St St St_zero St_add St_mul _ _ _ _ ih hG
    rw [pow_succ, show 2 * (m + 1 + 1) = 2 * (m + 1) + 2 by ring]
    exact this

theorem l10_term (k m : ℕ) (hm1 : 1 ≤ m) (hm : m ≤ k) (r : ℚ) (H G : Polynomial F)
    (hH : YW St 2 H) (hG : YW St 2 G) :
    St (2 * k + 2) ((Polynomial.C (Polynomial.C (Polynomial.C r)) * Polynomial.X ^ m * H *
        G ^ m).coeff k) ∧
      Dbl (2 * k + 2) ((Polynomial.C (Polynomial.C (Polynomial.C r)) * Polynomial.X ^ m * H *
        G ^ m).coeff k) := by
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  have hQ := YW_pow G hG m'
  have hS := YW_mul St St St St_zero St_add St_mul _ _ _ _ hH hQ (k - (m' + 1))
  have hD := YW_mul St St Dbl Dbl_zero Dbl_add Dbl_mul _ _ _ _ hH hQ (k - (m' + 1))
  have e : 2 * (k - (m' + 1)) + (2 + 2 * (m' + 1)) = 2 * k + 2 := by omega
  rw [e] at hS hD
  rw [show Polynomial.C (Polynomial.C (Polynomial.C r)) * Polynomial.X ^ (m' + 1) * H *
      G ^ (m' + 1) = Polynomial.C (Polynomial.C (Polynomial.C r)) *
      (Polynomial.X ^ (m' + 1) * (H * G ^ (m' + 1))) by ring,
    Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_mul', if_pos hm]
  exact ⟨St_Cmul _ _ _ hS, Dbl_Cmul _ _ _ hD⟩

/-- L10 (structure of the right-hand side): weight `≤ 2k+2`, resonant `z^1` part of weight
`≤ 2k+1`, and polynomial part with derivative `[k ≥ 1]`. -/
theorem L10_R_structure (β : ℕ → F) (k : ℕ) (hβ : ∀ j < k, Good j (β j)) :
    Wt (2 * k + 2) (Rform β k) ∧
      ((Rform β k).coeff 1 = 0 ∨ ((Rform β k).coeff 1).natDegree + 2 ≤ 2 * k + 1) ∧
      Polynomial.derivative ((Rform β k).coeff 0) = Polynomial.C (if k = 0 then (0 : ℚ) else 1) := by
  have hall : St (2 * k + 2) (Rform β k) ∧ Dbl (2 * k + 2) (Rform β k) := by
    unfold Rform
    rw [Polynomial.finsetSum_coeff]
    refine Finset.sum_induction _ (fun p => St (2 * k + 2) p ∧ Dbl (2 * k + 2) p)
      (fun a b ha hb => ⟨St_add _ _ _ ha.1 hb.1, Dbl_add _ _ _ ha.2 hb.2⟩)
      ⟨St_zero _, Dbl_zero _⟩ ?_
    intro m hm
    rw [Finset.mem_Icc] at hm
    exact l10_term k m hm.1 hm.2 _ _ _ (YW_H β k (m - 1) hβ) (YW_B β k (by omega) hβ)
  refine ⟨hall.1.1, ?_, Const.derivative_coeff_zero_Rform β k (fun j hj => (hβ j hj).1)⟩
  rcases hall.2 with h | h
  · exact Or.inl h
  · right; omega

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

/-- `Rfam c k` only depends on the columns `c j`, `j < k`. -/
theorem Rfam_congr (c c' : ℕ → PowerSeries ℚ) (k : ℕ) (h : ∀ j < k, c j = c' j) :
    Rfam c k = Rfam c' k := by
  have h1 : ∀ m, ∑ j ∈ Finset.range k, Polynomial.C (hdPS m (c j)) * Polynomial.X ^ j =
      ∑ j ∈ Finset.range k, Polynomial.C (hdPS m (c' j)) * Polynomial.X ^ j := fun m =>
    Finset.sum_congr rfl (fun j hj => by rw [h j (Finset.mem_range.mp hj)])
  have h2 : ∑ j ∈ Finset.range k, Polynomial.C (c j) * Polynomial.X ^ j =
      ∑ j ∈ Finset.range k, Polynomial.C (c' j) * Polynomial.X ^ j :=
    Finset.sum_congr rfl (fun j hj => by rw [h j (Finset.mem_range.mp hj)])
  simp only [Rfam, h1, h2]

/-- L7 (identification, from L3, L4, L8a, L9 by strong induction). -/
theorem L7_identify (α : ℕ → F) (hα : ∀ k, Good k (α k) ∧
      δ (α k) = Polynomial.C (Polynomial.C (if k = 0 then (1 : ℚ) else 0)) + α k + δ (Rform α k) ∧
      PowerSeries.constantCoeff (ev (α k)) = 0) (k : ℕ) : col k = ev (α k) := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    obtain ⟨_, hδ, h0⟩ := hα k
    have hR : Rfam (fun j => ev (α j)) k = Rfam col k :=
      Rfam_congr _ _ k (fun j hj => (ih j hj).symm)
    have hC : ∀ c : ℚ, ev (Polynomial.C (Polynomial.C c)) = PowerSeries.C c := by
      intro c
      show Polynomial.eval₂ Polynomial.coeToPowerSeries.ringHom (PowerSeries.exp ℚ)
        (Polynomial.C (Polynomial.C c)) = PowerSeries.C c
      rw [Polynomial.eval₂_C, Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_C]
    have e1 := L8a_ev_δ (α k)
    rw [hδ, map_add, map_add, hC, L8a_ev_δ, L9_ev_R, hR] at e1
    obtain ⟨hf, hf0⟩ := L3_ode k
    exact L4_unique _ _ _ _ hf e1.symm hf0 h0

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
