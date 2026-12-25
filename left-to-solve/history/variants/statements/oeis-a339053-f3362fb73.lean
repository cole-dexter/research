import Mathlib

/-!
# A339053: least k such that the first n-block in A339051 occurs in A339052 at the k-th term

Source: https://oeis.org/A339053

Name (from the entry): a(n) = least k such that the first n-block in A339051 occurs in A339052
beginning at the k-th term.

Conjecture (from the comment section of the entry, Clark Kimberling, Dec 08 2020):
The sequence begins with 4 3's, 6 7's, 62 45's, 116 117's, 1104 799's, followed by 2091.
Conjecture: the sequence includes infinitely many distinct numbers; if so, then every finite
block in A339051 occurs infinitely many times in A339052.

Formalization notes.
* W = A096270 is the infinite Fibonacci word, taken with offset 0 as in the entry A096270 and
  through its formula: W(n) = floor((n+1)*r) - floor(n*r) - 1 with r the golden ratio
  (`Real.goldenRatio`); W = 0, 1, 0, 1, 1, 0, 1, 0, 1, 1, ...  This is `fibWord`.
* A339051 (offset 0) is the even bisection of W, a(n) = [(2n+1)r] - [2nr] - 1 = W(2n), and
  A339052 (offset 0) is the odd bisection, a(n) = [(2n+2)r] - [(2n+1)r] - 1 = W(2n+1), as in
  the formulas of those entries; data 0, 0, 1, 1, 1, 0, ... and 1, 1, 0, 0, 1, 1, ...
* A339053 has offset 1. The first n-block of A339051 is A339051(0), ..., A339051(n-1). As in
  the example of the entry (Using offset 1 for A339052, ... a(1) = 3, a(5) = 7), positions in
  A339052 are counted from 1 here, so the k-th term of A339052 is `A339052 (k - 1)`, and
  `A339053 n` is the least k >= 1 with A339052(k-1+i) = A339051(i) for all i < n. (The
  conjecture is about the set of values, which does not depend on this choice of origin.)
* The values of the sequence are the set {a(n) : n >= 1}; infinitely many distinct numbers
  means this set is infinite. A finite block in A339051 is A339051(j), ..., A339051(j+L-1)
  for some j and length L, and it occurs infinitely many times in A339052 when infinitely
  many positions p have A339052(p+i) = A339051(j+i) for all i < L.
* The conjecture is stated as written: the first claim, and the implication of the if so
  clause.
-/

namespace OMA.S_oeis_a339053

/-- A096270 (offset 0), the infinite Fibonacci word: W(n) = floor((n+1)r) - floor(nr) - 1. -/
noncomputable def fibWord (n : ℕ) : ℤ :=
  ⌊((n : ℝ) + 1) * Real.goldenRatio⌋ - ⌊(n : ℝ) * Real.goldenRatio⌋ - 1

/-- A339051 (offset 0): the even bisection of the Fibonacci word, [(2n+1)r] - [2nr] - 1. -/
noncomputable def A339051 (n : ℕ) : ℤ := fibWord (2 * n)

/-- A339052 (offset 0): the odd bisection of the Fibonacci word, [(2n+2)r] - [(2n+1)r] - 1. -/
noncomputable def A339052 (n : ℕ) : ℤ := fibWord (2 * n + 1)

/-- A339053 (offset 1): the least k >= 1 such that the first n-block of A339051 occurs in
A339052 beginning at its k-th term (terms of A339052 counted from 1). -/
noncomputable def A339053 (n : ℕ) : ℕ :=
  sInf {k : ℕ | 1 ≤ k ∧ ∀ i < n, A339052 (k - 1 + i) = A339051 i}

/-- The sequence takes infinitely many distinct values; and if so, every finite block of
A339051 occurs infinitely many times in A339052. -/
theorem main : {v : ℕ | ∃ n, 1 ≤ n ∧ A339053 n = v}.Infinite ∧
    ({v : ℕ | ∃ n, 1 ≤ n ∧ A339053 n = v}.Infinite →
      ∀ j L : ℕ, {p : ℕ | ∀ i < L, A339052 (p + i) = A339051 (j + i)}.Infinite) := by
  sorry

end OMA.S_oeis_a339053
