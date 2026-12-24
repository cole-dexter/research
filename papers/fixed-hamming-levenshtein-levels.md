# Counting words at every fixed Hamming–Levenshtein gap

[alphaXiv v1](https://www.alphaxiv.org/abs/2612.counting-words-hamming-levenshtein-gapv1) · [DOI 10.5281/zenodo.25615473](https://doi.org/10.5281/zenodo.25615473)

Cole Dexter and GPT 6.2 Astra · December 1, 2026

For each positive gap $i$ and each alphabet size $s\ge2$, Theorem 1 gives an explicit finite sum for the number of length-$n$ words at that gap. For every sufficiently large length this count is a quasipolynomial in $n$. Its degree on every residue class is exactly $\lfloor i/2\rfloor+1$. This answers the fixed-gap enumeration asked in Question 6.2 of Alfuraidan, Algarni and Echi. [Joint PDF](fixed-hamming-levenshtein-levels.pdf) · [Joint TeX](fixed-hamming-levenshtein-levels.tex) · [Single-author PDF](arxiv/fixed-hamming-levenshtein-levels.pdf) · [Original question, page 15](https://www.rairo-ita.org/articles/ita/pdf/2026/01/ita20250087.pdf#page=15)

The gap of a word $u$ is the maximum of $H(u,v)-L(u,v)$ over all equal-length targets $v$ in the same alphabet. Here $H$ counts positional mismatches and $L$ charges one per substitution, insertion or deletion. The source asks about all words at a fixed positive value of the gap with at least three runs. Positive gap already implies at least three runs. Some adjacent questions in the same source prescribe the difference between word length and gap.

For a prescribed run-letter pattern, the paper expresses the gap as a maximum of minima of finitely many integer linear forms in the run lengths. This gives a simultaneous rational generating function in word length and gap for every such pattern. At fixed gap only finitely many run patterns contribute. Equation (2) then obtains the count for an arbitrary input length from finitely many binomial coefficients. Every coefficient and its precomputation range are specified from the gap alone, with alphabet multiplicities supplied by falling factorials in $s$. No unknown values of the fixed-gap sequence appear as input. The uniform precomputation bound is large. The verifier uses the smaller direct run-pattern formula to check practical examples. The asymptotic degree follows from a bound on the number of independent directions with zero gap, together with explicit two-letter word families attaining the bound.

## Prior results and scope

The source paper was received October 15, 2025, accepted April 23, 2026 and published online June 4, 2026. Its Sections 3–5 treat particular length-minus-gap classes and run statistics. The exact three-run result in our companion manuscript gives the full fixed level $i=1$. Ruth and Lladser identified the entire zero-gap class as words with at most two runs. [Source DOI](https://doi.org/10.1051/ita/2026020) · [Crossref publication record](https://api.crossref.org/works/10.1051/ita/2026020) · [Ruth and Lladser](https://doi.org/10.1016/j.disc.2022.113310)

The citing article by Said Algarni, published November 12, 2026, counts target strings at fixed edit radius around a prescribed source in a stable range of run lengths. Woods obtained general rationality results for Presburger counting. The proof here uses the geometry of the fixed-gap score to bound the denominator and determine its sharp degree. Searches of the original title, authors, citing publication and fixed-gap counting terms through December 1, 2026 identified no previous statement of this all-level degree formula. [Algarni’s sphere problem](https://doi.org/10.3390/a19110999) · [Woods](https://doi.org/10.1017/jsl.2015.4) · [Othman Echi’s publications](https://othman-echi.github.io/)

## Verification

The general enumeration and degree theorem have written proofs in the paper. The standard-library Python program verifies the bipartite-cover formula against a separate matching computation on individual positions for 471 complete small length profiles. It checks that stretching each input by two doubles the gap. It also compares the level-one and level-two enumerations against every binary word through length ten and ternary word through length eight, and tests the sharp-growth construction at gaps one through nine. [Verifier](../checks/fixed-hamming-levenshtein-levels/run_covers.py)

Run from the directory containing this papers folder.

```sh
python3 checks/fixed-hamming-levenshtein-levels/run_covers.py
python3 checks/fixed-hamming-levenshtein-levels/run_covers.py --count 8 3 2
```

The second command returns 672. The verifier requires Python 3.9 or later. Both manuscript editions were built twice with pdfLaTeX. The single-author edition credits Cole Dexter and describes GPT 6.2 Astra’s contribution to the mathematical reasoning, code and manuscript.
