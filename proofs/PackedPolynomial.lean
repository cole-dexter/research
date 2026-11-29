import BoundedDisplacementSeven
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Inductions
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Data.ZMod.Basic

-- Co-authors and owners: Cole Dexter and GPT 6.2 Astra.
namespace DisplacementPolynomial
open Polynomial

abbrev radix : ℕ := 2^64
abbrev prime : ℕ := 65521
abbrev K := ZMod prime

def digit (i a : ℕ) := a / radix^i % radix

theorem digit_succ (i a : ℕ) : digit (i+1) a = digit i (a/radix) := by
  simp [digit,Nat.div_div_eq_div_mul,Nat.pow_succ,Nat.mul_comm]

/-- The first n packed base-2^64 digits as a polynomial over the naturals. -/
noncomputable def unpack (n a : ℕ) : ℕ[X] := ∑ i ∈ Finset.range n, monomial i (digit i a)

theorem coeff_unpack (i n a : ℕ) : (unpack n a).coeff i = if i<n then digit i a else 0 := by
  simp [unpack,finsetSum_coeff,coeff_monomial]

theorem degree_unpack {n : ℕ} (a : ℕ) (hn : 0<n) : (unpack n a).natDegree ≤ n-1 := by
  apply natDegree_sum_le_of_forall_le
  intro i h
  have hi := Finset.mem_range.mp h
  exact (natDegree_monomial_le _).trans (by omega)

private theorem eval_split (p : ℕ[X]) : p.eval radix = p.divX.eval radix * radix + p.coeff 0 := by
  simpa using congrArg (fun t : ℕ[X] => t.eval radix) (p.divX_mul_X_add).symm

/-- Kronecker substitution recovers every coefficient when all coefficients fit in a lane. -/
theorem digit_eval (p : ℕ[X]) (h : ∀ i, p.coeff i < radix) (i : ℕ) :
    digit i (p.eval radix) = p.coeff i := by
  induction i generalizing p with
  | zero =>
    rw [eval_split]
    simp [digit,Nat.mod_eq_of_lt (h 0)]
  | succ i ih =>
    rw [digit_succ,eval_split,Nat.mul_comm _ radix,Nat.mul_add_div (by decide : 0<radix)]
    simp only [Nat.div_eq_of_lt (h 0),Nat.add_zero]
    exact (ih p.divX (fun j => by rw [coeff_divX]; exact h _)).trans coeff_divX

private theorem unpack_succ (n a : ℕ) :
    unpack (n+1) a = unpack n (a/radix)*X+C (a%radix) := by
  ext i
  cases i with
  | zero => simp [coeff_unpack,digit]
  | succ i => simp [coeff_unpack,coeff_mul_X,digit_succ]

theorem eval_unpack (n a : ℕ) (ha : a < radix^n) : (unpack n a).eval radix = a := by
  induction n generalizing a with
  | zero =>
    have : a=0 := by simpa using ha
    simp [this,unpack]
  | succ n ih =>
    rw [unpack_succ,eval_add,eval_mul,eval_X,eval_C,ih]
    · exact Nat.div_add_mod' a radix
    · rw [Nat.div_lt_iff_lt_mul (by decide)]
      simpa [Nat.pow_succ] using ha

def boundedDigits (bound : ℕ) : ℕ → ℕ → Bool
  | 0, a => a == 0
  | n+1, a => ((a &&& (2^64-1)) < bound) && boundedDigits bound n (a >>> 64)

private theorem low_digit (a : ℕ) : a &&& (2^64-1) = a%radix := Nat.and_two_pow_sub_one_eq_mod ..
private theorem right_lane (a : ℕ) : a >>> 64 = a/radix := Nat.shiftRight_eq_div_pow ..

theorem bounded_unpack {b n a : ℕ} (h : boundedDigits b n a = true) :
    a < radix^n ∧ ∀ i<n, digit i a < b := by
  induction n generalizing a with
  | zero => simpa [boundedDigits] using h
  | succ n ih =>
    simp only [boundedDigits,Bool.and_eq_true,decide_eq_true_eq, low_digit,right_lane] at h
    obtain ⟨ha,hb⟩ := ih h.2
    constructor
    · rw [Nat.pow_succ]
      exact (Nat.div_lt_iff_lt_mul (by decide)).mp ha
    · intro i hi
      cases i with
      | zero => simpa [digit,Displacement.prime,prime] using h.1
      | succ i => rw [digit_succ]; exact hb _ (by omega)

theorem from_reduced {n a : ℕ} (h : Displacement.reducedDigits n a = true) :
    boundedDigits prime n a = true := by
  induction n generalizing a with
  | zero => exact h
  | succ n ih =>
    simp only [Displacement.reducedDigits,Bool.and_eq_true] at h
    simp only [boundedDigits,Bool.and_eq_true,decide_eq_true_eq]
    exact ⟨of_decide_eq_true h.1,ih h.2⟩

theorem from_vanishes {n a : ℕ} (h : Displacement.vanishes n a = true) :
    ∀ i<n, (digit i a : K) = 0 := by
  induction n generalizing a with
  | zero => omega
  | succ n ih =>
    simp only [Displacement.vanishes,Bool.and_eq_true,beq_iff_eq,low_digit,right_lane] at h
    intro i hi
    cases i with
    | zero =>
      rw [← ZMod.natCast_mod, show digit 0 a % prime = 0 from by simpa [digit,Displacement.prime,prime] using h.1]
      simp
    | succ i => rw [digit_succ]; exact ih h.2 i (by omega)

end DisplacementPolynomial
