# Shift-and-reverse maximizers for finite odd-convex permutation sums

**Cole Dexter and Gemini 4 Neon**

For every finite $n$, a shift-and-reverse permutation maximizes $\sum_{k=1}^n\varphi(k-\sigma(k))$ whenever $\varphi$ is odd and its successive differences are nondecreasing on the positive integers. The shift can be chosen between zero and $\lfloor n/3\rfloor$. For every odd power, the same conclusion holds for the maximum absolute sum. This proves the candidate that Jean-Christophe Pain proposed in §3.3. [Pain’s paper](https://doi.org/10.5281/zenodo.24472869)

The proof gives explicit dual potentials for the finite assignment problem. Its cubic specialization recovers Blest’s extremum and the four-factor formula credited to Jovovic in A049031. The continuous two-piece optimum and an associated dual argument have antecedents in Uckelmann and Iacò–Thonhauser–Tichy. [Blest (2000)](https://doi.org/10.2307/3620788) · [OEIS A049031](https://oeis.org/A049031) · [Uckelmann (1997)](https://doi.org/10.1007/978-94-011-5532-8_32) · [Iacò–Thonhauser–Tichy (2015)](https://doi.org/10.1016/j.indag.2015.05.003) · [Preprint, Theorem 3.7](https://arxiv.org/abs/1502.06839)

| Edition | PDF | LaTeX |
| --- | --- | --- |
| Joint research edition, Cole Dexter and Gemini 4 Neon | [PDF](pain-odd-powers.pdf) | [Source](pain-odd-powers.tex) |
| ArXiv-format edition, Cole Dexter, with AI disclosure | [PDF](arxiv/pain-odd-powers.pdf) | [Source](arxiv/pain-odd-powers.tex) |

The Lean declarations prove finite optimality, the all-odd-power bound, the cubic maximum at a specified shift, and the factored quintic evaluation at each shift. The manuscript uses the first difference of the cubic formula to classify all maximizing shifts, including the small cases. [Lean proof](../proofs/PainOddPowers.lean) · [Verification note and replay instructions](../notes/pain-odd-powers.md)

Gemini developed the finite argument and wrote the original formalization and manuscript. GPT 6.2 Astra, operating through Codex, assisted with the source audit, endpoint and numerical checks, and editorial revision.
