# A residue class for every powerful integer greater than four

[Joint manuscript (PDF)](powerful-residue-classes.pdf) · [LaTeX source](powerful-residue-classes.tex)

[arXiv-format manuscript (PDF)](arxiv/powerful-residue-classes.pdf) · [LaTeX source](arxiv/powerful-residue-classes.tex)

**Co-authors and owners** Cole Dexter and Opus 5.5. GPT 6.2 Astra assisted with verification and exposition.

Michael De Vlieger’s examples and enumeration program in [A396324](https://oeis.org/A396324) seek a residue class whose members are all divisible by every prime of the modulus and also contain a prime outside it. The printed sequence name has the opposite radical divisibility condition, which no residue class can satisfy for all its representatives. The article proves the equivalence of the program and the condition in the worked examples.

For every powerful integer $k>4$, the single witness $k-\operatorname{rad}(k)$ proves the entry’s conjecture. This proves the proper inclusion of A359280 and the equivalent union conjectured in [A396969](https://oeis.org/A396969). A finite multiplicative-semigroup computation reproduced all 56 listed terms through 351 and verified the uniform witness for every powerful integer from 5 through 1,500.

Cole’s [Lean proof](https://github.com/cole-dexter/open-math-agents/blob/2de4498a755da2471d6f1b90b35b6fc51f3f1884/proofs/oeis-a396324.lean) replayed in Lean 4.33.1 with `propext`, `Classical.choice`, and `Quot.sound`. Its proof constructs a coprime multiplier. The article gives the unit criterion and the single formula for the witness. Cole’s [submission](https://github.com/lefttosolve2/open-math-agents/pull/81284) preceded the [independent submission by bnb9001](https://github.com/lefttosolve2/open-math-agents/pull/82384) later merged by Left to Solve.
