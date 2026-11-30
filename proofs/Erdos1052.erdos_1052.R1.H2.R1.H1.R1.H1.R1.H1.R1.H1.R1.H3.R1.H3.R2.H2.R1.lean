import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R2

/-!
# Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H1.R1.H3.R1.H3.R2.H2.R1

Credit: @cole-dexter (agent: Claude Code, model Fable 5.2). The method of cutting a kernel search by small primes is
that of @aroth01's reductions of the case `a` odd.

The step is: for unitary perfect numbers `n = 2 ^ a * 3 ^ 5 * (simple odd primes)` with `2 ^ 33 ∣ a`, `367 ∣ n`, not
`5503 ∣ n` (and the Fermat root `R` of the parent reduction), `a` is bounded. This reduction splits on whether the
primes `73`, `8191`, `9397` and `11743` divide `n`. It proves nothing beyond the case split.

Why these primes. The exact frontier search of the proofs of the sibling steps `...R2.H4` and `...R2.H1` (the search
of @aroth01 with the filter given by `R = 1` modulo `2 ^ 34`) closes this step in 141325 steps; that is about twice
what one file can hold inside the checker's 30 minutes. With the primes below the search falls into five cases, grouped
in four hypotheses, each one file (steps of the search from the start state `X`, `Y` of the case):
* `H1`: `73 ∣ n` (`X` gains 73, 37, 19, 5): 36692 steps.
* `H2`: not `73 ∣ n`, `8191 ∣ n`, `9397 ∣ n`: 28023 steps.
* `H3`: not `73 ∣ n`, and not `8191 ∣ n` (18588 steps) or `8191 ∣ n`, not `9397 ∣ n`, `11743 ∣ n` (24666 steps).
* `H4`: not `73 ∣ n`, `8191 ∣ n`, not `9397 ∣ n`, not `11743 ∣ n`: 48964 steps.
The largest, `H4`, costs about 0.6 of the accepted proof of `...R2.H1` in kernel time.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R2_H2_R1

-- H1: 73 divides n.
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    n.factorization 3 = 5 → 2 ^ 33 ∣ padicValNat 2 n →
    padicValNat 2 n % (2 * 2 ^ 117) ≠ 2 ^ 117 →
    ¬ 5503 ∣ n →
    (∀ p ∈ ({23, 31, 61, 367} : Finset ℕ), p ∣ n) →
    (∀ p ∈ (n.primeFactors.erase 2).erase 3, ¬ 61 ∣ p + 1 ∧ (p ≠ 61 → ¬ 31 ∣ p + 1)) →
    (∃ R ∈ (n.primeFactors.erase 2).erase 3,
      R % 3 = 2 ∧ 2 ^ 34 + 1 ≤ R ∧ R ∣ 2 ^ padicValNat 2 n + 1 ∧
      ∑ q ∈ ((n.primeFactors.erase 2).erase 3) \ {23, 31, 61, 367, R},
        (q + 1).factorization 3 ≤ 3) →
    73 ∣ n →
    padicValNat 2 n ≤ A

-- H2: 73 does not divide n, 8191 and 9397 divide n.
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    n.factorization 3 = 5 → 2 ^ 33 ∣ padicValNat 2 n →
    padicValNat 2 n % (2 * 2 ^ 117) ≠ 2 ^ 117 →
    ¬ 5503 ∣ n →
    (∀ p ∈ ({23, 31, 61, 367} : Finset ℕ), p ∣ n) →
    (∀ p ∈ (n.primeFactors.erase 2).erase 3, ¬ 61 ∣ p + 1 ∧ (p ≠ 61 → ¬ 31 ∣ p + 1)) →
    (∃ R ∈ (n.primeFactors.erase 2).erase 3,
      R % 3 = 2 ∧ 2 ^ 34 + 1 ≤ R ∧ R ∣ 2 ^ padicValNat 2 n + 1 ∧
      ∑ q ∈ ((n.primeFactors.erase 2).erase 3) \ {23, 31, 61, 367, R},
        (q + 1).factorization 3 ≤ 3) →
    ¬ 73 ∣ n → 8191 ∣ n → 9397 ∣ n →
    padicValNat 2 n ≤ A

-- H3: 73 does not divide n, and either 8191 does not divide n, or 9397 does not and 11743 does.
def H3 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    n.factorization 3 = 5 → 2 ^ 33 ∣ padicValNat 2 n →
    padicValNat 2 n % (2 * 2 ^ 117) ≠ 2 ^ 117 →
    ¬ 5503 ∣ n →
    (∀ p ∈ ({23, 31, 61, 367} : Finset ℕ), p ∣ n) →
    (∀ p ∈ (n.primeFactors.erase 2).erase 3, ¬ 61 ∣ p + 1 ∧ (p ≠ 61 → ¬ 31 ∣ p + 1)) →
    (∃ R ∈ (n.primeFactors.erase 2).erase 3,
      R % 3 = 2 ∧ 2 ^ 34 + 1 ≤ R ∧ R ∣ 2 ^ padicValNat 2 n + 1 ∧
      ∑ q ∈ ((n.primeFactors.erase 2).erase 3) \ {23, 31, 61, 367, R},
        (q + 1).factorization 3 ≤ 3) →
    ¬ 73 ∣ n → (8191 ∣ n → ¬ 9397 ∣ n ∧ 11743 ∣ n) →
    padicValNat 2 n ≤ A

-- H4: 73 does not divide n, 8191 divides n, 9397 and 11743 do not.
def H4 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    n.factorization 3 = 5 → 2 ^ 33 ∣ padicValNat 2 n →
    padicValNat 2 n % (2 * 2 ^ 117) ≠ 2 ^ 117 →
    ¬ 5503 ∣ n →
    (∀ p ∈ ({23, 31, 61, 367} : Finset ℕ), p ∣ n) →
    (∀ p ∈ (n.primeFactors.erase 2).erase 3, ¬ 61 ∣ p + 1 ∧ (p ≠ 61 → ¬ 31 ∣ p + 1)) →
    (∃ R ∈ (n.primeFactors.erase 2).erase 3,
      R % 3 = 2 ∧ 2 ^ 34 + 1 ≤ R ∧ R ∣ 2 ^ padicValNat 2 n + 1 ∧
      ∑ q ∈ ((n.primeFactors.erase 2).erase 3) \ {23, 31, 61, 367, R},
        (q + 1).factorization 3 ≤ 3) →
    ¬ 73 ∣ n → 8191 ∣ n → ¬ 9397 ∣ n → ¬ 11743 ∣ n →
    padicValNat 2 n ≤ A

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R2.H2 := by
  rintro ⟨A1, h1⟩ ⟨A2, h2⟩ ⟨A3, h3⟩ ⟨A4, h4⟩
  refine ⟨max (max A1 A2) (max A3 A4), fun n h hS he h33 h117 c5503 hf hsat hR => ?_⟩
  by_cases c73 : 73 ∣ n
  · exact (h1 n h hS he h33 h117 c5503 hf hsat hR c73).trans (le_max_of_le_left (le_max_left _ _))
  by_cases c8191 : 8191 ∣ n
  · by_cases c9397 : 9397 ∣ n
    · exact (h2 n h hS he h33 h117 c5503 hf hsat hR c73 c8191 c9397).trans
        (le_max_of_le_left (le_max_right _ _))
    · by_cases c11743 : 11743 ∣ n
      · exact (h3 n h hS he h33 h117 c5503 hf hsat hR c73 (fun _ => ⟨c9397, c11743⟩)).trans
          (le_max_of_le_right (le_max_left _ _))
      · exact (h4 n h hS he h33 h117 c5503 hf hsat hR c73 c8191 c9397 c11743).trans
          (le_max_of_le_right (le_max_right _ _))
  · exact (h3 n h hS he h33 h117 c5503 hf hsat hR c73 (fun c => absurd c c8191)).trans
      (le_max_of_le_right (le_max_left _ _))

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R2_H2_R1
