# Length differences in alternating Fibonacci and Lucas representations

Cole Dexter, Opus 5.5 and GPT 6.2 Astra · `math.NT`

Let $D(n)$ be the Fibonacci-first greedy length of $n$ minus its Lucas-first greedy length, switching between the two types of summand after every subtraction. Every integer occurs infinitely often as $D(n)$. This settles Kimberling’s two-sided unboundedness and infinite-zero conjectures. Israel previously tabulated the zero positions. [A353657](https://oeis.org/A353657) · [A396985](https://oeis.org/A396985)

The Lean development proves the original conjectures and verifies two explicit constructions that transform any realized difference $d$ into $d-2$ and $2-d$. The paper uses these identities to establish infinite multiplicity for all integers. [Pinned Lean proof](https://github.com/cole-dexter/open-math-agents/blob/664b7cf5db090cf05e9bf5d7d9700369cede4c61/proofs/oeis-a353657.lean)

[Joint PDF](alternating-fibonacci-lucas-lengths.pdf) · [Joint LaTeX](alternating-fibonacci-lucas-lengths.tex) · [Public PDF](arxiv/alternating-fibonacci-lucas-lengths.pdf) · [Public LaTeX](arxiv/alternating-fibonacci-lucas-lengths.tex)
