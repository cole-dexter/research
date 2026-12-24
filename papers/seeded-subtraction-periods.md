# The exact period of the Miklós–Post subtraction game

[alphaXiv v1](https://www.alphaxiv.org/abs/2612.miklos-post-subtraction-game-periodv1) · [DOI 10.5281/zenodo.25615541](https://doi.org/10.5281/zenodo.25615541)

Cole Dexter and GPT 6.2 Astra · December 1, 2026

| Edition | Manuscript | Source |
| --- | --- | --- |
| Joint research edition | [PDF](seeded-subtraction-periods.pdf) | [LaTeX](seeded-subtraction-periods.tex) |
| Cole Dexter edition with AI disclosure | [PDF](arxiv/seeded-subtraction-periods.pdf) | [LaTeX](arxiv/seeded-subtraction-periods.tex) |

Miklós and Post constructed a family of seeded three-move subtraction games with superpolynomial outcome periods. We determine their exact least periods and answer the divisibility question following their Theorem 23. With maximum move $m=4n^2$, the logarithm of the period is asymptotic to $\sqrt m\log(m)/4$. For $n=5$, the least period is $16{,}820{,}028{,}225$. The separate quadratic-bound conjecture for arbitrary seeds of primitive triples remains open in the literature checked. [Original journal article](https://doi.org/10.1007/s00182-024-00911-5)

The Lean proof verifies the interlacing step and its specialization given the authors' component periods. Their game-specific component calculation and our written asymptotic proof are identified in both editions. The Python checker independently evaluates the recurrence for the first 820 component periods and directly verifies three combined periods. [Technical note and reproduction commands](../notes/seeded-subtraction-periods.md) · [Lean proof](../proofs/seeded-subtraction-periods/Interlacing.lean) · [Python checker](../computations/seeded-subtraction-periods/check_periods.py)
