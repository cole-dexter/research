import Mathlib

/-!
# OEIS A104772 and A104774 — Goldbach encoding and decoding

Sources: https://oeis.org/A104772, https://oeis.org/A104774,
https://oeis.org/A020481 and https://oeis.org/A020482 (OEIS Foundation, CC BY-SA 4.0).

The entry asserts A104774(A104772(n)) = n for positive n in the encoding
based on Goldbach's conjecture. For even n > 2 encode n as p*q with
p+q = n. For odd n > 2 encode n as twice the code for n+1.
The name permits any prime pair. The formula picks the least summand
and its complement, equivalently the least product since p*(N-p)
increases for p ≤ N/2. The decoder has offset one, and zero denotes a
failed decoding. Natural subtraction implements its decrement when positive.

We distinguish correctness on the entire domain of the code from its
totality. The latter is equivalent to Goldbach. The last conjunct states
the round trip for the selected code under precisely this hypothesis.
-/

namespace OMA.S_oeis_a104772

def Goldbach : Prop :=
  ∀ N : ℕ, 4 ≤ N → Even N → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = N

/-- All codes permitted by the name, without choosing a Goldbach partition. -/
def Encodes (n m : ℕ) : Prop :=
  0 < n ∧ if n ≤ 2 then m = n else
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = n + n % 2 ∧ m = (1 + n % 2) * (p * q)

/-- Least valid code. Undefined inputs have no code. -/
noncomputable def A104772 (n : ℕ) : Option ℕ := by
  classical
  exact if h : ∃ m, Encodes n m then some (Nat.find h) else none

/-- Decode an odd semiprime by its two prime factors, allowing a square. -/
def A104774 (m : ℕ) : ℕ :=
  if m ≤ 4 then if m = 3 then 0 else m
  else if 2 ∣ m then A104774 (m / 2) - 1
  else if (m / m.minFac).Prime then m.minFac + m / m.minFac else 0
termination_by m
decreasing_by omega

theorem main :
    (∀ n m : ℕ, Encodes n m → A104774 m = n) ∧
    ((∀ n : ℕ, 0 < n → ∃ m : ℕ, Encodes n m) ↔ Goldbach) ∧
    (Goldbach → ∀ n : ℕ, 0 < n → (A104772 n).map A104774 = some n) := by
  sorry

end OMA.S_oeis_a104772
