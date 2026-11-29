import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Dynamics.PeriodicPts.Lemmas
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Div
import Mathlib.RingTheory.Coprime.Basic
import Mathlib.Tactic.Ring

-- Co-authors and owners: Cole Dexter and GPT 6.2 Astra.
-- The polynomial implication converting the modular certificate to a rank lower bound.

namespace BoundedDisplacement
open Polynomial

/-- If a shifted sequence has a reduced degree-(n+2) Padé approximation through
degree 2n+2, no nonzero polynomial of degree ≤ n+1 can clear all Hankel rows.
The hypothesis on R*S-T expresses the vanishing of those rows. -/
theorem no_short_hankel_relation {K : Type*} [Field K] (n : ℕ)
    (P Q S R T : K[X]) (hQ : Q.natDegree = n+2) (hP : P.natDegree ≤ n+1)
    (hR : R.natDegree ≤ n+1) (hT : T.natDegree ≤ n)
    (hcop : IsCoprime Q P)
    (hpade : X^(2*n+3) ∣ Q*S - P)
    (hrel : X^(2*n+3) ∣ R*S - T) : R = 0 := by
  have hd : X^(2*n+3) ∣ R*P-Q*T := by
    obtain ⟨A,hA⟩ := hpade
    obtain ⟨B,hB⟩ := hrel
    refine ⟨Q*B-R*A, ?_⟩
    calc
      R*P-Q*T = Q*(R*S-T)-R*(Q*S-P) := by ring
      _ = X^(2*n+3)*(Q*B-R*A) := by rw [hA,hB]; ring
  have hl : (R*P-Q*T).natDegree < 2*n+3 := by
    have h₁ := natDegree_mul_le (p := R) (q := P)
    have h₂ := natDegree_mul_le (p := Q) (q := T)
    have h₃ := natDegree_sub_le (R*P) (Q*T)
    omega
  have he : R*P = Q*T := by
    apply sub_eq_zero.mp
    apply eq_zero_of_dvd_of_natDegree_lt hd
    simpa using hl
  have hdiv : Q ∣ R := hcop.dvd_of_dvd_mul_right ⟨T, he⟩
  exact eq_zero_of_dvd_of_natDegree_lt hdiv (by omega)



/-- A reduced Padé certificate makes the square Hankel matrix of the prefix injective. -/
theorem hankel_kernel_trivial {K : Type*} [Field K] (n : ℕ)
    (P Q S : K[X]) (hQ : Q.natDegree = n+2) (hP : P.natDegree ≤ n+1)
    (hcop : IsCoprime Q P) (hpade : X^(2*n+3) ∣ Q*S-P)
    (v : Fin (n+2) → K)
    (hzero : ∀ i : Fin (n+2), ∑ j : Fin (n+2), v j * S.coeff (i.val+j.val) = 0) :
    ∀ j, v j = 0 := by
  classical
  let R : K[X] := ∑ j : Fin (n+2), monomial (n+1-j.val) (v j)
  let T : K[X] := ∑ c ∈ Finset.range (n+1), monomial c ((R*S).coeff c)
  have hR : R.natDegree ≤ n+1 := by
    apply natDegree_sum_le_of_forall_le
    intro j _
    exact (natDegree_monomial_le _).trans (Nat.sub_le _ _)
  have hT : T.natDegree ≤ n := by
    apply natDegree_sum_le_of_forall_le
    intro i hi
    exact (natDegree_monomial_le _).trans (by simpa using hi)
  have coeffT (i : ℕ) : T.coeff i = if i < n+1 then (R*S).coeff i else 0 := by
    simp [T, finsetSum_coeff, coeff_monomial]
  have hg (i : Fin (n+2)) : (R*S).coeff (i.val+n+1) = 0 := by
    rw [show R*S = ∑ j : Fin (n+2), monomial (n+1-j.val) (v j) * S by
          simp only [R, Finset.sum_mul]]
    rw [finsetSum_coeff, ← hzero i]
    apply Finset.sum_congr rfl
    intro j _
    have hj := j.isLt
    rw [show i.val+n+1 = (i.val+j.val)+(n+1-j.val) by omega, coeff_monomial_mul]
  have rel : X^(2*n+3) ∣ R*S-T := by
    apply X_pow_dvd_iff.mpr
    intro i hi
    rw [coeff_sub, coeffT]
    by_cases h : i < n+1
    · simp [h]
    · let j : Fin (n+2) := ⟨i-(n+1),by omega⟩
      have := hg j
      have hji : j.val+n+1=i := by dsimp [j]; omega
      simpa [h,hji] using this
  have hR0 := no_short_hankel_relation n P Q S R T hQ hP hR hT hcop hpade rel
  intro j
  have hc := congrArg (fun p : K[X] => p.coeff (n+1-j.val)) hR0
  have inj : Function.Injective (fun i : Fin (n+2) => n+1-i.val) := by
    intro a b hab
    apply Fin.ext
    have ha := a.isLt
    have hb := b.isLt
    dsimp at hab
    omega
  simpa [R, finsetSum_coeff, coeff_monomial, inj.eq_iff] using hc

open Finset Matrix

private theorem det_ne_zero_of_finite_kernel {K : Type*} [Field K] [Fintype K]
    {d : ℕ} (A : Matrix (Fin d) (Fin d) K)
    (hker : ∀ v, A.mulVec v = 0 → v = 0) : A.det ≠ 0 := by
  classical
  have inj : Function.Injective A.mulVec := by
    intro x y h
    have hsub : A.mulVec (x-y) = 0 := by rw [Matrix.mulVec_sub, h, sub_self]
    exact sub_eq_zero.mp (hker _ hsub)
  have surj := (Finite.injective_iff_surjective (f := A.mulVec)).mp inj
  choose col hc using surj
  let B : Matrix (Fin d) (Fin d) K := fun i j => col ((1 : Matrix (Fin d) (Fin d) K).col j) i
  have hAB : A*B = 1 := by
    ext i j
    exact congrFun (hc ((1 : Matrix (Fin d) (Fin d) K).col j)) i
  intro h
  have hmul := congrArg Matrix.det hAB
  simp [Matrix.det_mul, h] at hmul

/-- Trivial kernel over one finite field certifies trivial rational kernel for
an integer matrix. No reduction of rational coefficients is required. -/
theorem rational_kernel_of_finite_field {K : Type*} [Field K] [Fintype K]
    {d : ℕ} (A : Matrix (Fin d) (Fin d) ℤ)
    (hker : ∀ v : Fin d → K, (A.map (fun z => (z : K))).mulVec v = 0 → v = 0)
    (v : Fin d → ℚ) (hv : (A.map (fun z => (z : ℚ))).mulVec v = 0) : v = 0 := by
  have hK := det_ne_zero_of_finite_kernel _ hker
  have hZ : A.det ≠ 0 := by
    intro h
    apply hK
    rw [← Int.cast_det, h, Int.cast_zero]
  have hQ : (A.map (fun z => (z : ℚ))).det ≠ 0 := by
    rw [← Int.cast_det]
    exact_mod_cast hZ
  have hinj := Matrix.mulVec_injective_iff.mpr (Matrix.linearIndependent_cols_of_det_ne_zero hQ)
  exact hinj (hv.trans (Matrix.mulVec_zero _).symm)

/-- A homogeneous rational relation on consecutive terms, starting at `start`.
Coefficients are listed from the current term to the last, at offset `r`. -/
def RelationFrom (a c : ℕ → ℚ) (r start : ℕ) : Prop :=
  ∀ n, start ≤ n → ∑ j ∈ range (r+1), c j * a (n+j) = 0

/-- A recurrence with nonzero constant coefficient propagates any eventual
homogeneous relation backwards, including relations with a different order. -/
theorem relation_from_zero_of_eventual {a c q : ℕ → ℚ} {r h start : ℕ}
    (hq : RelationFrom a q h 0) (hq0 : q 0 ≠ 0)
    (he : RelationFrom a c r start) : RelationFrom a c r 0 := by
  let b (n : ℕ) := ∑ j ∈ range (r+1), c j * a (n+j)
  have hb (n : ℕ) : ∑ i ∈ range (h+1), q i * b (n+i) = 0 := by
    simp only [b, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro j _
    simpa [Finset.mul_sum, Nat.add_right_comm, mul_left_comm] using
      congrArg (fun z => c j * z) (hq (n+j) (Nat.zero_le _))
  have extend (k : ℕ) (tail : ∀ n, k+1 ≤ n → b n = 0) : ∀ n, k ≤ n → b n = 0 := by
    intro n hn
    by_cases hnk : n = k
    · subst n
      have hz : ∑ i ∈ range h, q (i+1) * b (k+(i+1)) = 0 := by
        apply Finset.sum_eq_zero
        intro i _
        rw [tail _ (by omega), mul_zero]
      have eqn := hb k
      rw [Finset.sum_range_succ', hz] at eqn
      simpa [hq0] using eqn
    · exact tail n (by omega)
  change ∀ n, 0 ≤ n → b n = 0
  change ∀ n, start ≤ n → b n = 0 at he
  induction start with
  | zero => exact he
  | succ k ih => exact ih (extend k he)

/-- A modular Hankel window beginning after the onset of a rational relation
bounds its order. The final coefficient must be nonzero. -/
theorem hankel_bound_from_window {K : Type*} [Field K] [Fintype K]
    (a : ℕ → ℤ) (offset d : ℕ)
    (hker : ∀ v : Fin d → K,
      (∀ i : Fin d, ∑ j : Fin d, v j * (a (offset+i.val+j.val) : K) = 0) → ∀ j, v j = 0)
    {c : ℕ → ℚ} {r start : ℕ} (hc : RelationFrom (fun n => (a n : ℚ)) c r start)
    (hstart : start ≤ offset) (hlast : c r ≠ 0) : d ≤ r := by
  classical
  by_contra! hsmall
  let M : Matrix (Fin d) (Fin d) ℤ := fun i j => a (offset+i.val+j.val)
  let v (j : Fin d) : ℚ := if j.val ≤ r then c j.val else 0
  have hv : (M.map (fun z => (z : ℚ))).mulVec v = 0 := by
    funext i
    change (∑ j : Fin d, (a (offset+i.val+j.val) : ℚ) * (if j.val ≤ r then c j.val else 0)) = 0
    rw [Fin.sum_univ_eq_sum_range (fun j => (a (offset+i.val+j) : ℚ) * (if j ≤ r then c j else 0))]
    have subset : range (r+1) ⊆ range d := Finset.range_mono (by omega)
    rw [← Finset.sum_subset subset (fun j _ hnot => by
      have hj : ¬ j ≤ r := by simpa [Finset.mem_range, Nat.lt_succ_iff] using hnot
      simp [hj])]
    rw [← hc (offset+i.val) (by omega)]
    apply Finset.sum_congr rfl
    intro j hj
    have hjr : j ≤ r := by simpa [Finset.mem_range, Nat.lt_succ_iff] using hj
    simp [hjr, mul_comm]
  have hv0 := rational_kernel_of_finite_field (K := K) M (fun u hu => by
    funext j
    apply hker u _ j
    intro i
    simpa [M, Matrix.map, Matrix.mulVec, dotProduct, mul_comm] using congrFun hu i) v hv
  exact hlast (by simpa [v] using congrFun hv0 ⟨r, hsmall⟩)

/-- A rational recurrence with nonzero constant coefficient makes an early
Hankel certificate valid for an arbitrary eventual relation. -/
theorem hankel_bound_on_eventual_order {K : Type*} [Field K] [Fintype K]
    (a : ℕ → ℤ) (offset d : ℕ)
    (hker : ∀ v : Fin d → K,
      (∀ i : Fin d, ∑ j : Fin d, v j * (a (offset+i.val+j.val) : K) = 0) → ∀ j, v j = 0)
    {q : ℕ → ℚ} {h : ℕ} (hrev : RelationFrom (fun n => (a n : ℚ)) q h 0) (hq0 : q 0 ≠ 0)
    {c : ℕ → ℚ} {r start : ℕ} (hc : RelationFrom (fun n => (a n : ℚ)) c r start)
    (hlast : c r ≠ 0) : d ≤ r :=
  hankel_bound_from_window a offset d hker (relation_from_zero_of_eventual hrev hq0 hc) (Nat.zero_le _) hlast

/-- Over a finite field, an injective state transition repeats every early
Hankel window arbitrarily late. This version only requires the reduction of
the observed integer sequence to arise from the finite dynamics. -/
theorem hankel_bound_from_finite_transfer {K U : Type*} [Field K] [Fintype K] [Finite U]
    (a : ℕ → ℤ) (offset d : ℕ) (step : U → U) (hs : Function.Injective step)
    (seed : U) (observe : U → K) (ha : ∀ n, (a n : K) = observe (step^[n] seed))
    (hker : ∀ v : Fin d → K,
      (∀ i : Fin d, ∑ j : Fin d, v j * (a (offset+i.val+j.val) : K) = 0) → ∀ j, v j = 0)
    {c : ℕ → ℚ} {r start : ℕ} (hc : RelationFrom (fun n => (a n : ℚ)) c r start)
    (hlast : c r ≠ 0) : d ≤ r := by
  obtain ⟨period, hp, cycle⟩ := hs.mem_periodicPts seed
  have cycles : step^[period*start] seed = seed := cycle.mul_const start
  have moves (n : ℕ) : (a (n + period*start) : K) = (a n : K) := by
    rw [ha, ha, Function.iterate_add_apply, cycles]
  apply hankel_bound_from_window (K := K) a (offset+period*start) d _ hc _ hlast
  · intro v hv
    apply hker v
    intro i
    convert hv i using 1
    apply Finset.sum_congr rfl
    intro j _
    rw [show offset+period*start+i.val+j.val = (offset+i.val+j.val)+period*start by omega, moves]
  · have := Nat.mul_le_mul_right start (show 1 ≤ period by omega)
    omega

/-- A reduced Padé certificate for the observed prefix of a finite invertible
transfer excludes eventual rational recurrences below the denominator degree. -/
theorem pade_lower_bound_on_rational_order {K U : Type*} [Field K] [Fintype K] [Finite U]
    (a : ℕ → ℤ) (offset n : ℕ) (step : U → U) (hs : Function.Injective step)
    (seed : U) (observe : U → K) (ha : ∀ j, (a j : K) = observe (step^[j] seed))
    (P Q S : K[X]) (hQ : Q.natDegree = n+2) (hP : P.natDegree ≤ n+1)
    (hcop : IsCoprime Q P) (hpade : X^(2*n+3) ∣ Q*S-P)
    (hcoeff : ∀ i j : Fin (n+2), S.coeff (i.val+j.val) = (a (offset+i.val+j.val) : K))
    {c : ℕ → ℚ} {r start : ℕ} (hc : RelationFrom (fun j => (a j : ℚ)) c r start)
    (hlast : c r ≠ 0) : n+2 ≤ r := by
  apply hankel_bound_from_finite_transfer a offset (n+2) step hs seed observe ha _ hc hlast
  intro v hv
  apply hankel_kernel_trivial n P Q S hQ hP hcop hpade v
  simpa only [hcoeff] using hv

end BoundedDisplacement
