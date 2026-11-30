import Mathlib

/-!
# A353657: a(n) = A353655(n) - A353656(n).

Source: https://oeis.org/A353657

Conjecture (from the comment section of the entry, Clark Kimberling, May 04 2022):
Conjectures: a(n) = 0 for infinitely many n, and (a(n)) is unbounded below and above.

Definitions (from the entries A353655 and A353656, Clark Kimberling, May 2022):
* A353655(n) is the number of terms in the Fibonacci-Lucas representation FL(n) of n, defined
  for n >= 1 as the sum t(1) + t(2) + ... + t(k), where t(1) is the greatest Fibonacci number
  (A000045(k), with k >= 2) that is <= n, t(2) is the greatest Lucas number (A000032(k), with
  k >= 1) that is <= n - t(1), and so on: the greedy algorithm is applied to find successive
  greatest Fibonacci and Lucas numbers, in alternating order, with sum n.
* A353656(n) is the number of terms in the Lucas-Fibonacci representation LF(n) of n, defined
  in the same way but starting with the greatest Lucas number (A000032(k), k >= 1) that is <= n,
  then the greatest Fibonacci number (A000045(k), k >= 2) <= n - t(1), and so on.
* For example FL(7) = 5 + 1 + 1 and LF(7) = 7, so a(7) = 3 - 1 = 2.

Formalization notes.
* Fibonacci numbers are `Nat.fib` (A000045, fib 0 = 0, fib 1 = 1). The Lucas numbers `lucas`
  are A000032: lucas 0 = 2, lucas 1 = 1, lucas (n + 2) = lucas n + lucas (n + 1). As in the
  entries, only A000045(k) with k >= 2 (the values 1, 2, 3, 5, 8, ...) and A000032(k) with
  k >= 1 (the values 1, 3, 4, 7, 11, ...; so 2 = A000032(0) is not allowed) are used.
* `maxFib n` (resp. `maxLucas n`) is the greatest allowed Fibonacci (resp. Lucas) number that
  is <= n, written as the supremum of the finite, nonempty (for n >= 1) set of such numbers.
* After the first greedy term of FL(m) is removed, the remaining terms of FL(m) are exactly
  the greedy Lucas-Fibonacci representation of the remainder, and vice versa. So the term counts
  satisfy numFL 0 = numLF 0 = 0 and, for m >= 1, numFL m = 1 + numLF (m - maxFib m) and
  numLF m = 1 + numFL (m - maxLucas m). Thus numFL n = A353655(n) and numLF n = A353656(n)
  for n >= 1, and a n = A353657(n) (offset 1); the value at n = 0 is never used.
* The conjecture is stated for the indices n >= 1 of the sequence: the set of n >= 1 with
  a(n) = 0 is infinite, for every integer M some n >= 1 has a(n) < M (unbounded below), and
  for every integer M some n >= 1 has a(n) > M (unbounded above).
-/

namespace OMA.S_oeis_a353657

/-- The Lucas numbers A000032: 2, 1, 3, 4, 7, 11, ... -/
def lucas : ℕ → ℕ
  | 0 => 2
  | 1 => 1
  | n + 2 => lucas n + lucas (n + 1)

/-- `m` is a Fibonacci number A000045(k) with k >= 2. -/
def IsFib (m : ℕ) : Prop := ∃ k, 2 ≤ k ∧ Nat.fib k = m

/-- `m` is a Lucas number A000032(k) with k >= 1. -/
def IsLucas (m : ℕ) : Prop := ∃ k, 1 ≤ k ∧ lucas k = m

/-- The greatest Fibonacci number A000045(k), k >= 2, that is <= n (for n >= 1). -/
noncomputable def maxFib (n : ℕ) : ℕ := sSup {m | IsFib m ∧ m ≤ n}

/-- The greatest Lucas number A000032(k), k >= 1, that is <= n (for n >= 1). -/
noncomputable def maxLucas (n : ℕ) : ℕ := sSup {m | IsLucas m ∧ m ≤ n}

mutual
/-- The number of terms of the Fibonacci-Lucas representation FL(n): A353655(n) for n >= 1. -/
noncomputable def numFL : ℕ → ℕ
  | 0 => 0
  | n + 1 => 1 + numLF (n + 1 - maxFib (n + 1))
termination_by n => n
decreasing_by
  have : 1 ≤ maxFib (n + 1) := le_csSup ⟨n + 1, fun _ h => h.2⟩ ⟨⟨2, le_rfl, rfl⟩, by omega⟩
  omega
/-- The number of terms of the Lucas-Fibonacci representation LF(n): A353656(n) for n >= 1. -/
noncomputable def numLF : ℕ → ℕ
  | 0 => 0
  | n + 1 => 1 + numFL (n + 1 - maxLucas (n + 1))
termination_by n => n
decreasing_by
  have : 1 ≤ maxLucas (n + 1) := le_csSup ⟨n + 1, fun _ h => h.2⟩ ⟨⟨1, le_rfl, rfl⟩, by omega⟩
  omega
end

/-- A353657: a(n) = A353655(n) - A353656(n). -/
noncomputable def a (n : ℕ) : ℤ := (numFL n : ℤ) - numLF n

theorem main : {n : ℕ | 1 ≤ n ∧ a n = 0}.Infinite ∧
    (∀ M : ℤ, ∃ n, 1 ≤ n ∧ a n < M) ∧ (∀ M : ℤ, ∃ n, 1 ≤ n ∧ M < a n) := by
  sorry

end OMA.S_oeis_a353657
