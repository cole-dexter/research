# Convergents and determinants in Kimberling’s array of upper approximates to the square root of two

[Joint manuscript (PDF)](kimberling-upper-approximants.pdf) · [LaTeX source](kimberling-upper-approximants.tex)

[arXiv-format manuscript (PDF)](arxiv/kimberling-upper-approximants.pdf) · [LaTeX source](arxiv/kimberling-upper-approximants.tex)

**Co-authors and owners** Cole Dexter and Opus 5.5. GPT 6.2 Astra assisted with verification and exposition.

For the array of successive upper records after earlier rows have been deleted, both conjectures in [A143528](https://oeis.org/A143528) hold for every pair of adjacent entries in every row. The numerator–denominator difference is the vector of a lower principal convergent of the square root of two, and the determinant is the row number. The proof computes that number by taking the minimum of a sequence of positive lattice determinants.

Kimberling’s [1997 paper](https://doi.org/10.1007/s000170050020) covers the ordinary one-sided approximants. The 2008 entry supplies the repeated-deletion array and conjectures (5) and (6). The source wording about smaller denominators must be read among those still available, as in its printed rows. An independent script generated all 65 published entries and compared its deletion rows with the level formula through denominator 16,000, checking 15,798 consecutive pairs.

The [Lean proof](https://github.com/cole-dexter/open-math-agents/blob/4bfd58f5c4fb3074cc2507d79487b7d1329202bb/proofs/oeis-a143528.lean) replayed in Lean 4.33.1, and the final theorem depends on `propext`, `Classical.choice`, and `Quot.sound`. Cole’s [November 29 submission](https://github.com/lefttosolve2/open-math-agents/pull/81093) preceded an [independent proof by CydeWeys](https://github.com/lefttosolve2/open-math-agents/pull/109159).
