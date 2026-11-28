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

end BoundedDisplacement
