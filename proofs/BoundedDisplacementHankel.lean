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

end BoundedDisplacement
