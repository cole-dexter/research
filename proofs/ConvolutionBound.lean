import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.Algebra.Order.BigOperators.Group.Finset

-- Co-authors and owners: Cole Dexter and GPT 6.2 Astra.
namespace DisplacementPolynomial

open Polynomial

/-- Only the first `D+1` coefficients of the left factor can contribute to a
convolution when its degree is at most `D`. -/
theorem coeff_mul_le (p q : Polynomial ℕ) (D B : ℕ) (hp : p.natDegree ≤ D)
    (hpc : ∀ i, p.coeff i ≤ B) (hqc : ∀ i, q.coeff i ≤ B) (i : ℕ) :
    (p*q).coeff i ≤ (D+1)*B*B := by
  rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  let f := fun j : ℕ => p.coeff j * q.coeff (i-j)
  change (∑ j ∈ Finset.range (i+1), f j) ≤ (D+1)*B*B
  have hcut : (∑ j ∈ Finset.range (min D i + 1), f j) =
      ∑ j ∈ Finset.range (i+1), f j := by
    apply Finset.sum_subset (Finset.range_mono (by omega))
    intro j hj hskip
    have hji := Finset.mem_range.mp hj
    have hmin : ¬ j < min D i + 1 := fun h => hskip (Finset.mem_range.mpr h)
    simp [f, coeff_eq_zero_of_natDegree_lt (show p.natDegree < j by omega)]
  rw [← hcut]
  calc
    ∑ j ∈ Finset.range (min D i + 1), f j
        ≤ ∑ _j ∈ Finset.range (min D i + 1), B*B :=
      Finset.sum_le_sum fun j _ => Nat.mul_le_mul (hpc j) (hqc (i-j))
    _ = (min D i + 1)*(B*B) := by simp
    _ ≤ (D+1)*(B*B) := Nat.mul_le_mul_right _ (by omega)
    _ = (D+1)*B*B := (Nat.mul_assoc _ _ _).symm

/-- A single width-seven certificate product fits in each 64-bit lane. -/
theorem coeff_product_lt (p q : Polynomial ℕ) (hp : p.natDegree ≤ 3559)
    (hpc : ∀ i, p.coeff i ≤ 65521) (hqc : ∀ i, q.coeff i ≤ 65521) (i : ℕ) :
    (p*q).coeff i < 2^64 :=
  (coeff_mul_le p q 3559 65521 hp hpc hqc i).trans_lt (by decide)

/-- The integer-polynomial expression used for the packed Bézout identity of
the width-seven certificate fits coefficientwise into its 64-bit lanes. -/
theorem coeff_two_products_add_C_lt (p q u v : Polynomial ℕ)
    (hp : p.natDegree ≤ 3559) (hu : u.natDegree ≤ 3559)
    (hpc : ∀ i, p.coeff i ≤ 65521) (hqc : ∀ i, q.coeff i ≤ 65521)
    (huc : ∀ i, u.coeff i ≤ 65521) (hvc : ∀ i, v.coeff i ≤ 65521) (i : ℕ) :
    (p*q + u*v + C (65521-1)).coeff i < 2^64 := by
  have hpq := coeff_mul_le p q 3559 65521 hp hpc hqc i
  have huv := coeff_mul_le u v 3559 65521 hu huc hvc i
  simp only [coeff_add, coeff_C]
  split <;> omega

end DisplacementPolynomial
