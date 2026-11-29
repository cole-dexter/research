import BoundedDisplacementInjective
import BoundedDisplacementHankel

-- Co-authors and owners: Cole Dexter and GPT 6.2 Astra.
namespace BoundedDisplacement

open Polynomial

/-- The finite boundary mask, with the first k positions reserved. -/
def boundaryMask (k : ℕ) : Mask k :=
  ⟨2^k-1,by
    have hpow : 2^k ≤ 2^(2*k) := Nat.pow_le_pow_right (by decide) (by omega)
    have hpos : 0 < 2^k := Nat.two_pow_pos k
    omega⟩

/-- Permutations whose displacement is nonzero and bounded by k. -/
noncomputable def derangementCount (k n : ℕ) : ℕ :=
  Nat.card {σ : Equiv.Perm (Fin n) // IsBoundedDerangement k σ}

/-- The powers of the finite-field row transfer are the actual DP counts reduced in the field. -/
theorem iterate_rowOperator_count {K : Type*} [Field K] (k target n : ℕ) (s : Mask k) :
    ((rowOperator (A:=K) k)^[n] (fun t => if t.val = target then 1 else 0)) s =
      (transferCount k target n s : K) := by
  induction n generalizing s with
  | zero =>
    simp only [Function.iterate_zero_apply,transferCount]
    split <;> simp
  | succ n ih =>
    rw [Function.iterate_succ_apply',rowOperator,transferCount,Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro a _
    exact ih (stepMask s a.val)

/-- A Padé certificate for an actual prefix of bounded-displacement derangement
counts bounds the order of every eventual rational recurrence for these counts. -/
theorem derangement_pade_lower_bound {K : Type*} [Field K] [Fintype K]
    (k : ℕ) (hk : 0<k) (offset n : ℕ) (P Q S : K[X])
    (hQ : Q.natDegree = n+2) (hP : P.natDegree ≤ n+1)
    (hcop : IsCoprime Q P) (hpade : X^(2*n+3) ∣ Q*S-P)
    (hcoeff : ∀ i j : Fin (n+2),
      S.coeff (i.val+j.val) = (derangementCount k (offset+i.val+j.val) : K))
    {c : ℕ → ℚ} {r start : ℕ}
    (hc : RelationFrom (fun i => (derangementCount k i : ℚ)) c r start)
    (hlast : c r ≠ 0) : n+2 ≤ r := by
  let a (j : ℕ) : ℤ := derangementCount k j
  let step := rowOperator (A:=K) k
  let seed (t : Mask k) : K := if t.val = 2^k-1 then 1 else 0
  let observe (v : Mask k → K) := v (boundaryMask k)
  have track (j : ℕ) : (a j : K) = observe (step^[j] seed) := by
    change (((derangementCount k j : ℕ) : ℤ) : K) =
      ((rowOperator (A:=K) k)^[j] seed) (boundaryMask k)
    rw [Int.cast_natCast,show derangementCount k j = _ from (transferCount_eq_derangements j k).symm]
    exact (iterate_rowOperator_count k (2^k-1) j (boundaryMask k)).symm
  apply pade_lower_bound_on_rational_order (start:=start) a offset n step (rowOperator_injective hk)
    seed observe track P Q S hQ hP hcop hpade _ _ hlast
  · simpa only [a,Int.cast_natCast] using hcoeff
  · simpa only [a,Int.cast_natCast] using hc

end BoundedDisplacement
