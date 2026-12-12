import Mathlib

/-!
# Computing the Chern number of a three-generator semigroup ring

Source https://mathoverflow.net/questions/191790 by Pham Hung Quy
Credit @cole-dexter and GPT-6 via Codex

The question asks for the complexity of computing e₁ from a,b,c.
We give a two-query reduction to fixed-dimensional projected lattice
counting, with a linear bound on the binary length of all query data.
The polynomial-time algorithm for this primitive is the external theorem
of Barvinok and Woods, Short rational generating functions for lattice
point problems, Theorems 1.7 and 2.6.

For k[[X^a,X^b,X^c]], the exponents of monomials of the t-th power
of the maximal ideal are exactly the sums with at least t summands.
The surviving monomials form a basis of the quotient. Thus we use the
exponent count for its length and t = n+1 in the question.
The equation for all sufficiently large t uniquely specifies e₁.
-/

namespace OMA.S_mo_191790

def exponents (a b c t : ℕ) : Set ℕ :=
  {x | ∃ i j k : ℕ, t ≤ i + j + k ∧ x = a * i + b * j + c * k}

noncomputable def hilbert (a b c t : ℕ) : ℕ :=
  (exponents a b c 0 \ exponents a b c t).ncard

/-- Count distinct images of lattice points of the bounded simplex
i,j,k ≥ 0 and a*i + b*j + c*k ≤ L−1 for positive weights. -/
noncomputable def projected (a b c L : ℕ) : ℕ :=
  {x : ℕ | x < L ∧ ∃ i j k : ℕ, x = a * i + b * j + c * k}.ncard

theorem main : ∀ a b c : ℕ, 0 < a → a < b → b < c → Nat.gcd (Nat.gcd a b) c = 1 →
    let L := 2 * a * c
    let P := projected a (b - a) (c - a) L
    let Q := projected a b c L
    Q ≤ P ∧ P ≤ L ∧ (∀ w : ℕ, c < 2 ^ w → L < 2 ^ (2 * w + 1)) ∧
    ∀ t : ℕ, 2 * a ≤ t →
      (exponents a b c 0 \ exponents a b c t).Finite ∧
      hilbert a b c t + (P - Q) = a * t := by
  sorry

end OMA.S_mo_191790
