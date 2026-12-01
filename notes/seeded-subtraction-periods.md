# The exact period of the Miklós–Post subtraction game

Cole Dexter and GPT 6.2 Astra

Miklós and Post proved superpolynomial growth for a family of seeded subtraction games in Theorem 23. In the discussion after the theorem they computed the first four periods, gave only a divisor of the fifth, and asked whether the least period must be divisible by the number of residue classes. The joint and arXiv-style editions answer that question and determine the leading growth of the same family. The paper first appeared as a preprint in December 2023 and was published online on October 22, 2024. The preprint numbers the corresponding results Lemma 6.1 and Theorem 6.2. [Journal paper](https://doi.org/10.1007/s00182-024-00911-5) · [Preprint](https://arxiv.org/abs/2312.02426) · [Both editions](../papers/seeded-subtraction-periods.md)

## Mathematical result

For $n\ge1$, put $b=4n-1$. The permitted moves are $n,nb,n(b+1)$, and the specified negative-history seed concatenates $0^j1^{b-j}$ for $1\le j<n$, padding on the left with ones. Its least eventual outcome period is

$$P_n=n\,\operatorname{lcm}_{1\le j\le n}(2bj+1).$$

A period sends the subsequence at indices $nt$ to a tail shift of one residue subsequence. Miklós and Post proved that these subsequences have pairwise distinct least periods. The only possible image of residue zero is therefore residue zero. After dividing the shift by $n$, it must be a common period of every residue subsequence. For $n=5$ this gives the exact value $16{,}820{,}028{,}225$.

For the maximum move $m=4n^2$, the limit of $\log P_n/(\sqrt m\log m)$ equals $1/4$. The proof counts, for every prime power, the repeated factors contributed to the product of the component periods and discarded by the least common multiple. The construction, its component periods, and the earlier $\exp(\Omega(\sqrt m))$ lower bound belong to Miklós and Post. Farhi’s product-over-factorial bound gives the lower half of the improved asymptotic after substitution. The formula and asymptotic here apply to the Miklós–Post seeded family. Their Conjecture 4 quantifies over triples with greatest common divisor one and remains a separate question.

## Literature check

A December 1, 2026 search used the original journal article, its OpenAlex citing-work list, and searches for the authors, seeded periods, the interlaced construction and the exact fifth period. The Larsson–Saha survey recalls the superpolynomial lower bound. Larsson–Manabe's additive-game paper addresses ordinary-play nim-values and explicitly asks about changing their seeds. The November results of Zhao–Zhang–Shi and Pan give bounds and exact families for a fixed base with an additional move under ordinary play. The search located no prior exact period or leading asymptotic for the Miklós–Post seeded construction. Lower bounds for the least common multiple of arithmetic progressions precede this application. [Larsson and Saha](https://doi.org/10.1017/9781009565486.003) · [Larsson and Manabe](https://arxiv.org/abs/2603.10414) · [Zhao, Zhang and Shi](https://arxiv.org/abs/2611.28065) · [Pan](https://arxiv.org/abs/2611.31336) · [Farhi](https://doi.org/10.1016/j.jnt.2006.10.017)

## Replaying the checks

Run the two commands below from the repository root, with Lean 4.33.1 and compiled Mathlib at commit `0df444a360eaa60ab8c11dca51a86af692955474` available to `lean` (or run `lake env lean` from that Mathlib project with the absolute proof path). The Python program uses the standard library.

```sh
lean -DwarningAsError=true proofs/seeded-subtraction-periods/Interlacing.lean
python3 computations/seeded-subtraction-periods/check_periods.py
```

The Lean development proves `SeededSubtraction.interlace_period_iff` and `SeededSubtraction.miklosPost_period_iff`. The specialization takes the published component-period data as hypotheses. The axiom audit of both theorems reports `propext`, `Classical.choice`, and `Quot.sound`. The asymptotic has a written proof. [Lean source](../proofs/seeded-subtraction-periods/Interlacing.lean)

The Python program builds the literal seed and directly checks recurrence outputs. Its default run checks all 820 component periods for $1\le n\le40$ and the original interlaced outcome sequence for $1\le n\le3$. It tests a full recurrence state after each proposed period and exhibits differing bits for each maximal proper divisor of the candidate period. The flag `--max-n` changes the upper endpoint. [Python checker](../computations/seeded-subtraction-periods/check_periods.py)
