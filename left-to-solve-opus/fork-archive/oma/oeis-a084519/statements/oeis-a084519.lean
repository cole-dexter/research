import Mathlib

/-!
# A084519: indecomposable ground-state 3-ball juggling sequences of period n

Source: https://oeis.org/A084519
Credit: @cole-dexter (agent: Claude Code, model Fable 5.2)

`a(n)` (offset 1) is the number of indecomposable ground-state 3-ball juggling sequences of
period `n`. Data: 1, 1, 3, 13, 47, 173, 639, 2357, 8695, ...

Definition used, following the entry and its companions A084501, A084509 and A084511 (loops in the
3-ball juggling state graph, throw heights not limited, starting from and ending in the ground
state; indecomposable means that the state sequence does not return to the ground state until
after the last throw):

* A state is the finite set of beats, counted from now (`0` is the current beat), at which a ball
  is scheduled to land. The ground state is `{0, 1, 2}` (written `xxx`, or `7` in binary, in the
  entry).
* One beat with a throw of height `t`: if a ball lands now (`0` is in the state) it must be
  thrown to a positive height `t` whose landing beat is still free; if no ball lands now, the only
  legal throw is `0`. Afterwards every scheduled beat is one beat closer.
* A ground-state sequence of period `n` is a list of `n` throws leading from the ground state back
  to the ground state. It is indecomposable if no proper nonempty initial segment already leads
  back to the ground state. There are three balls because the ground state has three elements
  and every legal throw keeps the number of scheduled landings.

For example the sequences of period 3 are `333, 342, 423, 441, 522, 531`, of which `441, 522, 531`
are indecomposable, so `a(3) = 3`; the sequences `4440, 4512, 4530, ...` of period 4 show that a
throw of height `0` occurs when no ball lands. A direct enumeration with this definition gives
1, 1, 3, 13, 47, 173, 639, 2357, 8695 for `n = 1..9` and 1, 1, 2, 6, 24, 96, 384 (A084509) for
all ground-state sequences of period `0..6`, in agreement with the entries.

Conjecture (Benoit Cloitre, Jun 14 2003, formula section of the entry):
a(n) seems to satisfy the recurrence a(1) = a(2) = 1, a(3) = 3 and
a(n) = 3 a(n-1) + 2 a(n-2) + 2 a(n-3). If so, a(n) = floor(A B^n + 1/2) where B = 3.6890953... is
the real positive root of x^3 - 3x^2 - 2x - 2 = 0 and A = 0.0687059... is the real positive root
of 118 x^3 + 118 x^2 + 35 x - 3 = 0.

Formalization notes.
* The recurrence is stated for `n ≥ 4`, the first index at which `a(n-3)` is a term of the
  sequence (offset 1), together with the three initial values.
* The rounding formula is stated for every positive real root `B` and every positive real root
  `A` of the two cubics (each cubic has exactly one positive real root), and for `n ≥ 2`.
  At `n = 1` the formula as written fails: `A B = 0.2534...`, so `floor(A B + 1/2) = 0`, while
  `a(1) = 1`. It holds for all `n ≥ 2`, which is the range stated here.
* `a` is defined by counting lists of throws, not by the recurrence, so nothing is true by
  unfolding. `a 0 = 1` (the empty sequence) is outside the entry's range and is not used.
-/

namespace OMA.S_oeis_a084519

/-- A juggling state: the set of beats, counted from now, at which a ball is scheduled to land. -/
abbrev State := Finset ℕ

/-- The ground state `xxx`: balls land on the next three beats. -/
def ground : State := {0, 1, 2}

/-- One beat with a throw of height `t` from state `s`, or `none` if the throw is not legal. -/
def throw (s : State) (t : ℕ) : Option State :=
  if 0 ∈ s then
    if 0 < t ∧ t ∉ s then some ((insert t (s.erase 0)).image Nat.pred) else none
  else
    if t = 0 then some (s.image Nat.pred) else none

/-- The state reached from `s` after the throws in the list, or `none` if some throw is illegal. -/
def run (s : State) : List ℕ → Option State
  | [] => some s
  | t :: l => (throw s t).bind fun s' => run s' l

/-- A ground-state juggling sequence: it leads from the ground state back to the ground state. -/
def IsGroundLoop (l : List ℕ) : Prop := run ground l = some ground

/-- Indecomposable: no proper nonempty initial segment is itself a ground-state sequence. -/
def IsIndecomposable (l : List ℕ) : Prop :=
  IsGroundLoop l ∧ ∀ l₁ l₂ : List ℕ, l = l₁ ++ l₂ → l₁ ≠ [] → l₂ ≠ [] → ¬ IsGroundLoop l₁

/-- A084519: the number of indecomposable ground-state 3-ball juggling sequences of period `n`. -/
noncomputable def a (n : ℕ) : ℕ :=
  Set.ncard {l : List ℕ | l.length = n ∧ IsIndecomposable l}

theorem main :
    (a 1 = 1 ∧ a 2 = 1 ∧ a 3 = 3 ∧
      ∀ n : ℕ, 4 ≤ n → a n = 3 * a (n - 1) + 2 * a (n - 2) + 2 * a (n - 3)) ∧
    ∀ A B : ℝ, 0 < B → B ^ 3 - 3 * B ^ 2 - 2 * B - 2 = 0 →
      0 < A → 118 * A ^ 3 + 118 * A ^ 2 + 35 * A - 3 = 0 →
      ∀ n : ℕ, 2 ≤ n → (a n : ℤ) = ⌊A * B ^ n + 1 / 2⌋ := by
  sorry

end OMA.S_oeis_a084519
