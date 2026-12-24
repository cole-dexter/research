# Three-run words and the deficit-four class of the Hamming–Levenshtein gap

[alphaXiv v1](https://www.alphaxiv.org/abs/2612.three-run-words-hamming-levenshtein-gapv1) · [DOI 10.5281/zenodo.25615477](https://doi.org/10.5281/zenodo.25615477)

Cole Dexter and GPT 6.2 Astra. Repository manuscript. [Joint PDF](three-run-hamming-levenshtein.pdf) · [Standalone LaTeX](three-run-hamming-levenshtein.tex) · [arXiv-format PDF](arxiv/three-run-hamming-levenshtein.pdf) · [Standalone arXiv-format LaTeX](arxiv/three-run-hamming-levenshtein.tex)

## The questions and their answers

Fix a finite alphabet of at least two letters. The gap of a reference word is the maximum, over all equal-length target words, of the Hamming distance minus the unit-cost Levenshtein distance. Hamming distance counts positions that differ. Levenshtein distance counts the fewest insertions, deletions and substitutions. A run is a maximal consecutive block of one letter. The questions below were posed by Monther Alfuraidan, Said Algarni and Othman Echi in *RAIRO — Theoretical Informatics and Applications* 60 (2026), article 19. [Source, §6](https://doi.org/10.1051/ita/2026020)

- **Conjecture 6.1 is true.** The gap of every three-run word equals the length of its shortest run. The authors had already proved the lower bound in Proposition 2.10. The paper proves the matching upper bound for every target and alphabet. If the reference is `AAABBBAAA`, all nine positions differ from `BBBAAABBB`, but six edits suffice. A gap of three is the largest possible for this reference.
- **Conjecture 6.4 is false.** The ternary word `aabcaabb` has five runs and gap four. Deleting its initial `aa` and appending `aa` gives `bcaabbaa`, which differs in every position. Its only doubled factors are `aa`, `aa`, `bb`, so it cannot have the required doubled-letter skeleton. This refutes the proposed necessity. The source's sufficient condition remains valid.
- **Question 6.3 has closed counting formulas.** The paper characterizes the additional words and gives both counts for every requested length and alphabet size, as well as the exact range of equality. At length eight over three letters, 2,316 words have gap four and 276 are convenient augmentations in the source's terminology. With the other 2,016 words included, the proposed equality misses 24.

A direct use of Conjecture 6.1 is a lossless rejection rule. If a candidate differs from a three-run reference in more than $k+m$ positions, where $m$ is the shortest run, its edit distance exceeds $k$. The additive allowance is the smallest one that works for all targets and thresholds. The general matching formula also gives an exact score for any word. Our implementation takes $O(nr)$ time and $O(n)$ space for length $n$ and $r$ runs. Earlier unrestricted alignment algorithms already attain this order of time. [Executable reference implementation](../computations/three-run-edit-gap/run_gap.py) · [Prior run-length alignment algorithm](https://doi.org/10.1137/S0097539702402007)

## Verification and reproduction

The formal development verifies the three-run equality for arbitrary lengths and letters, connects the distance to minimum single-edit scripts, and verifies the eight-letter counterexample. Lean also verifies the corrected classification. The counting formulas have written proofs. The scripts below cross-check the formulas over explicitly bounded finite ranges. [Lean source and theorem names](../proofs/three-run-edit-gap/)

From the repository root, use Lean 4.33.1 with its matching Mathlib in the environment, a C++17 compiler, and Python 3.

```sh
sh proofs/three-run-edit-gap/check.sh
c++ -std=c++17 -O2 -Wall -Wextra -Werror checks/three-run-edit-gap/check_gap.cpp -o /tmp/check-three-run-gap
/tmp/check-three-run-gap
python3 computations/three-run-edit-gap/check_run_gap.py
python3 computations/three-run-edit-gap/check_defect_four.py
bash papers/build.sh three-run-hamming-levenshtein
```

The C++ replay checks both three-run patterns, including equal outer letters, through length 64 and compares the formula directly with ordinary edit distance over all equal-length targets through length eight for alphabets of two, three and four letters. The run-based Python implementation is cross-checked against a letterwise alignment algorithm on 18,032 exhaustive cases and 400 seeded examples. The final Python replay enumerates words by letter-equality pattern with their exact multiplicities. It checks both distributions from length six through lengths 13, 10, 9 and 8 for alphabet sizes two, three, four and five respectively. [Three-run replay](../checks/three-run-edit-gap/check_gap.cpp) · [Run transfer replay](../computations/three-run-edit-gap/check_run_gap.py) · [Counting replay](../computations/three-run-edit-gap/check_defect_four.py)
