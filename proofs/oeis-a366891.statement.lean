import Mathlib

/-!
# A366891: Lexicographically earliest infinite sequence such that a(i) = a(j) => A365425(i) = A365425(j), A206787(A163511(i)) = A206787(A163511(j)) and A336651(A163511(n)) = A336651(A163511(j)) for all i, j >= 0.

Source: https://oeis.org/A366891

Conjecture (COMMENTS section of the entry, Antti Karttunen, Nov 04 2023):
Restricted growth sequence transform of the triplet [A365425(n), A206787(A163511(n)),
A336651(A163511(n))], and also by conjecture, of sequence b(n) = A351040(A163511(n)).

Formalization notes.
* Restricted growth sequence (RGS) transform, as in the rgs_transform PARI program of the
  entry: the first value gets 1, each new value gets the next unused positive integer, and a
  repeated value gets the number given to its first occurrence. `rgs f n` is defined directly
  as the number of distinct values among `f 0, ..., f m`, where `m` is the index of the first
  occurrence of `f n`; indices start at 0.
* A366891 has offset 0 and is the RGS transform of the triplet over `n >= 0` (the name and the
  first half of the comment). A351040 has offset 1 and is the RGS transform of the triplet
  [A336158(n), A206787(n), A336651(n)] over `n >= 1` (its name), encoded through the 0-based
  transform of the shifted triplet at index `n - 1`. A163511 has offset 0 with A163511(0) = 1
  and positive values, so `A351040 (A163511 n)` is always evaluated at an index `>= 1`.
* Auxiliary sequences, following the PARI programs of the entries: A000265 (odd part),
  A046523 (smallest number with the same prime signature), A163511 (the binary-digit
  construction of its PARI program, with `Nat.nth Nat.Prime 0 = 2`), A206787 (sum of divisors
  d with 2d squarefree), A336651 (multiplicative, a(2^e) = 1, a(p^e) = p^(e-1) for odd p),
  A336158(n) = A046523(A000265(n)), A365425(n) = A046523(A000265(A163511(n))).
  The computable parts were checked against the data of the entries.
* The conjecture: for every `n >= 0`, A366891(n) equals the n-th term of the RGS transform of
  b(n) = A351040(A163511(n)), b indexed from 0.
-/

namespace OMA.S_oeis_a366891

open Classical in
/-- The index of the first occurrence of the value `f n` in `f 0, f 1, ...`. -/
noncomputable def firstIdx {α : Type*} (f : ℕ → α) (n : ℕ) : ℕ :=
  Nat.find (⟨n, rfl⟩ : ∃ k, f k = f n)

open Classical in
/-- Restricted growth sequence transform of `f` (indices from 0): the value at `n` is the number
of distinct values among `f 0, ..., f m`, where `m` is the first index with `f m = f n`. So the
first value gets 1, each new value gets the next unused number, and a repeated value gets the
number assigned at its first occurrence. This is the lexicographically earliest sequence of
positive integers with `rgs f i = rgs f j ↔ f i = f j`. -/
noncomputable def rgs {α : Type*} (f : ℕ → α) (n : ℕ) : ℕ :=
  ((Finset.range (firstIdx f n + 1)).image f).card

/-- A000265: odd part of `n`. -/
def A000265 (n : ℕ) : ℕ := n / 2 ^ n.factorization 2

/-- The exponents of the prime factorization of `n`, in nonincreasing order. -/
def signature (n : ℕ) : List ℕ := (n.primeFactors.val.map n.factorization).sort (· ≥ ·)

/-- A046523: smallest number with the same prime signature as `n`:
`2^e1 * 3^e2 * 5^e3 * ...` with `e1 ≥ e2 ≥ ...` the exponents of `n`. -/
noncomputable def A046523 (n : ℕ) : ℕ :=
  ∏ i ∈ Finset.range (signature n).length, Nat.nth Nat.Prime i ^ (signature n).getD i 0

/-- Helper for A163511 (`i` is the index of the current prime, `nth Nat.Prime 0 = 2`): reading
the binary digits of `n` from the least significant end, a 0 bit multiplies by the current
prime, a 1 bit (other than the leading one) moves to the next prime, and the leading 1 bit
contributes a final factor of the current prime. -/
noncomputable def A163511aux (i : ℕ) (n : ℕ) : ℕ :=
  if h : n ≤ 1 then Nat.nth Nat.Prime i
  else if n % 2 = 0 then Nat.nth Nat.Prime i * A163511aux i (n / 2)
  else A163511aux (i + 1) (n / 2)
termination_by n
decreasing_by all_goals omega

/-- A163511 (offset 0): `a 0 = 1`; for `n ≥ 1` as in the PARI program of the entry. -/
noncomputable def A163511 (n : ℕ) : ℕ := if n = 0 then 1 else A163511aux 0 n

/-- A206787: sum of the divisors `d` of `n` such that `2d` is squarefree (odd squarefree divisors). -/
def A206787 (n : ℕ) : ℕ := ∑ d ∈ n.divisors with Squarefree (2 * d), d

/-- A336651: odd part of `n` divided by its largest squarefree divisor; multiplicative with
`a(2^e) = 1` and `a(p^e) = p^(e-1)` for odd primes `p`. -/
def A336651 (n : ℕ) : ℕ := ∏ p ∈ n.primeFactors, if p = 2 then 1 else p ^ (n.factorization p - 1)

/-- A336158: `A046523(A000265(n))`. -/
noncomputable def A336158 (n : ℕ) : ℕ := A046523 (A000265 n)

/-- A365425 (offset 0): `A046523(A000265(A163511(n)))`. -/
noncomputable def A365425 (n : ℕ) : ℕ := A046523 (A000265 (A163511 n))

/-- A351040 (offset 1): the restricted growth sequence transform of the triplet
`[A336158(n), A206787(n), A336651(n)]` over `n ≥ 1`; `A351040 n` is its value at `n ≥ 1`
(index `n - 1` of the 0-based transform of the shifted triplet). -/
noncomputable def A351040 (n : ℕ) : ℕ :=
  rgs (fun k => (A336158 (k + 1), A206787 (k + 1), A336651 (k + 1))) (n - 1)

/-- A366891 (offset 0): the restricted growth sequence transform of the triplet
`[A365425(n), A206787(A163511(n)), A336651(A163511(n))]` over `n ≥ 0`. -/
noncomputable def A366891 (n : ℕ) : ℕ :=
  rgs (fun k => (A365425 k, A206787 (A163511 k), A336651 (A163511 k))) n

/-- The conjecture: A366891 is also the restricted growth sequence transform of
`b(n) = A351040(A163511(n))`. -/
theorem main : ∀ n : ℕ, A366891 n = rgs (fun k => A351040 (A163511 k)) n := by
  sorry

end OMA.S_oeis_a366891
