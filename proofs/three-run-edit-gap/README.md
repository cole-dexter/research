# Certificates for the Hamming–Levenshtein gap

Cole Dexter and GPT 6.2 Astra. The declarations use words of length $n$ represented by functions on the finite index set $\mathrm{Fin}(n)$. Levenshtein cost is one per insertion, deletion or substitution.

- [Alignment.lean](Alignment.lean) proves that maximizing the Hamming minus edit distance over all equal-length targets equals maximizing the alignment score over increasing partial matchings of the source with itself. It constructs an attaining target and identifies the corresponding weighted subsequence maximum.
- [EditPaths.lean](EditPaths.lean) and [EditMetric.lean](EditMetric.lean) connect this distance to the minimum length of an ordinary edit script at arbitrary positions. The theorem for indexed words is `ThreeRunGap.lev_isLeast_script_ofFn`.
- [ThreeRuns.lean](ThreeRuns.lean) proves the upper bound for every increasing matching. [Witness.lean](Witness.lean) constructs a shift attaining it. `ThreeRunGap.threeRuns_hl` gives the equality for any alphabet with decidable equality and adjacent distinct run letters, allowing the first and last letters to coincide.
- [Counterexample.lean](Counterexample.lean) proves that the eight-letter word in the paper has five runs, exact gap four, and cannot contain the three disjoint doubled factors with the consecutive distinct letters required by the proposed augmentation. The combined declaration is `ThreeRunGap.Counterexample.disproving_word`.

- [FourRuns.lean](FourRuns.lean) proves the corrected characterization in the low-run regime in `ThreeRunGap.deficit_four_by_runs`. Its condition compares letters two positions apart between starts of adjacent repetitions.

With Lean 4.33.1 and its matching Mathlib in the environment, run `sh proofs/three-run-edit-gap/check.sh` from the repository root. It copies the sources into an empty temporary directory, compiles them with warnings as errors, and prints the audited axioms. The counting formulas have written proofs in the [paper](../../papers/three-run-hamming-levenshtein.pdf).
