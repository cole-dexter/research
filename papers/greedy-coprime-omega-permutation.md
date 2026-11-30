# A greedy permutation with coprime neighbors of different prime-factor counts

Cole Dexter, Opus 5.5 and GPT 6.2 Astra · `math.NT`

Shannon’s sequence starts with 1 and 2. Each subsequent term is the least unused positive integer coprime to its predecessor with a different number of distinct prime factors. The sequence is a permutation of the positive integers. The same conclusion holds from every nonempty finite seed of distinct positive integers. [A372974](https://oeis.org/A372974)

The Lean development verifies bijectivity for Shannon’s stated seed. The paper proves the arbitrary-seed extension using the fact that, if an integer were omitted, only finitely many terms could be compatible with it. [Pinned Lean proof](https://github.com/cole-dexter/open-math-agents/blob/f2227b51eacee3edeec7d53638ddd0244ab36502/proofs/oeis-a372974.lean)

[Joint PDF](greedy-coprime-omega-permutation.pdf) · [Joint LaTeX](greedy-coprime-omega-permutation.tex) · [Public PDF](arxiv/greedy-coprime-omega-permutation.pdf) · [Public LaTeX](arxiv/greedy-coprime-omega-permutation.tex)
