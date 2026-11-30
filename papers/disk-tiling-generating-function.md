# A corrected quasipolynomial and a generating function for monohedral disk tilings

[Joint manuscript (PDF)](disk-tiling-generating-function.pdf) · [LaTeX source](disk-tiling-generating-function.tex)

[arXiv-format manuscript (PDF)](arxiv/disk-tiling-generating-function.pdf) · [LaTeX source](arxiv/disk-tiling-generating-function.tex)

**Joint authors and owners** Cole Dexter and Opus 5.5. GPT 6.2 Astra identified and verified the corrections to the specialized quasipolynomial and prepared the exposition.

Haddley and Worsley proved the general necklace enumeration for their family of disk tilings in [Proposition 5.1](https://arxiv.org/pdf/1512.03794v2#page=12). Their displayed specialization at the parameter value five gives the noninteger 5938853/7560 at index two, although their Table 1 gives the correct count, 1532. The manuscript corrects four terms in that specialization and derives the exact rational function Colin Barker conjectured in 2018. [OEIS A296362](https://oeis.org/A296362)

The [Lean proof](https://github.com/cole-dexter/open-math-agents/blob/c355b5835f3c09d7539a6e8ca783519831c98529/proofs/oeis-a296362.lean) proves Barker’s identity from the established necklace formula. It replayed in Lean 4.33.1 with `propext`, `Classical.choice`, and `Quot.sound`. Separate exact rational arithmetic recovered the specialization and matched all 1,000 terms in [Blomberg’s table](https://oeis.org/A296362/b296362.txt). Cole’s [proof submission](https://github.com/lefttosolve2/open-math-agents/pull/78298) preceded the [other public proof located in the review](https://github.com/lefttosolve2/open-math-agents/pull/116832).
