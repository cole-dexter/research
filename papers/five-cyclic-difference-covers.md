# Fifteen marks suffice for five cyclic difference covers

[Download the PDF](five-cyclic-difference-covers.pdf) · [LaTeX source](five-cyclic-difference-covers.tex)

**arXiv manuscript copy (Cole Dexter)** · [PDF](arxiv/five-cyclic-difference-covers.pdf) · [LaTeX source](arxiv/five-cyclic-difference-covers.tex)

**Co-authors and owners** Cole Dexter (@cole-dexter) and GPT 6.2 Astra

## Abstract

We construct a difference cover with 15 marks in each cyclic group of order 164, 165, 167, 169 and 171. Each construction improves by one mark on the corresponding cover in Appendix A of Adam Savard’s 2015 thesis. A counting argument gives a lower bound of 14 at each order. We provide the five sets, the multiplicities of their differences and a Lean proof of both bounds. [Savard, *Difference Covers*](https://adamsavard.com/static/html/UndergradThesis.pdf) · [Lean proof](../proofs/CyclicDifferenceCovers.lean)

## The extremal question

Write $C_n=\mathbb{Z}/n\mathbb{Z}$. A set of marks $D\subseteq C_n$ is a *difference cover* if every residue $r$ can be written as $x-y$ with $x,y\in D$. Geometrically, if the marks lie on a circle of $n$ equally spaced positions, then every possible directed displacement occurs between two marks. Let $\Delta(C_n)$ be the smallest number of marks in such a cover. [Banakh and Gavrylkiv, *Difference bases in cyclic groups*](https://arxiv.org/abs/1702.02631)

**Theorem.** For each $n\in\{164,165,167,169,171\}$,
$$
14\leq \Delta(C_n)\leq 15.
$$

For the lower bound, a set of $k$ marks has $k(k-1)$ ordered pairs of distinct marks. Each pair accounts for at most one nonzero residue. A cover therefore satisfies $n\leq k(k-1)+1$. With 13 marks the right side is 157, smaller than each order in the theorem. It remains to exhibit a 15-mark cover for each order.

## Constructions and proof of coverage

The entries are representatives in $[0,n-1]$. Both orders of subtraction are allowed.

| $n$ | Marks of $D$ |
|---:|---|
| 164 | 2, 20, 28, 51, 57, 66, 71, 87, 90, 131, 132, 134, 144, 148, 159 |
| 165 | 3, 13, 15, 18, 58, 63, 75, 81, 94, 119, 127, 128, 141, 148, 152 |
| 167 | 4, 32, 58, 62, 70, 83, 103, 105, 116, 123, 132, 133, 139, 142, 147 |
| 169 | 1, 2, 3, 6, 13, 22, 31, 39, 44, 66, 100, 117, 123, 132, 146 |
| 171 | 0, 1, 4, 16, 38, 43, 57, 64, 85, 95, 114, 139, 152, 163, 169 |

For $r\ne 0$, let $h(r)$ count the ordered pairs in $D^2$ with difference $r$. The table below gives the number of nonzero residues with each observed multiplicity. It can be reproduced by initializing $n$ counters to zero and incrementing counter $(x-y)\bmod n$ once for each ordered pair $x\ne y$ in the row above.

| $n$ | $h=1$ | $h=2$ | $h=3$ | $h=6$ | Distinct nonzero residues |
|---:|---:|---:|---:|---:|---:|
| 164 | 122 | 35 | 6 | 0 | 163 |
| 165 | 120 | 42 | 2 | 0 | 164 |
| 167 | 124 | 40 | 2 | 0 | 166 |
| 169 | 132 | 30 | 6 | 0 | 168 |
| 171 | 144 | 18 | 6 | 2 | 170 |

Each row accounts for $n-1$ distinct nonzero residues and all $15\cdot14=210$ ordered pairs of distinct marks. The remaining residue, zero, is $x-x$ for any listed mark. This proves the upper bound.

Two of the covers have a short description. For order 169, the five orbits of $1,2,3,6,13$ under multiplication by 22 each contribute three marks. For order 171, start with $0,1,38,57,114$ and close under multiplication by 4. Their orbit sizes are $1,9,3,1,1$. These symmetries reduced the search to unions of orbits. For the other three orders, the search varied one mark at a time and counted the cyclic distances still missing.

## Comparison and formal verification

Savard’s Appendix A gives 16-mark sets for all five moduli. At other orders, Ed Pegg Jr. lists 14-mark covers at 144, 145, 147 and 148, and Dmitry Kamenetsky gives a 15-mark cover at 176. Since subtraction depends on the modulus, a construction at 176 does not by itself settle any of the five cases here. In each of our cases the exact minimum still depends on whether a 14-mark cover exists. [Savard’s table](https://adamsavard.com/static/html/UndergradThesis.pdf) · [Pegg’s table](https://mathoverflow.net/a/498280) · [Kamenetsky’s construction](https://math.stackexchange.com/a/5087376)

The Lean source checks that each list has 15 distinct elements of `Fin n` and that each residue has an ordered pair of witnesses. Its theorem `countingBound` proves the counting inequality for arbitrary positive $n$. To reproduce the check from the repository root with Lean 4.33.1, run `lean -DwarningAsError=true proofs/CyclicDifferenceCovers.lean`. [Formal proof](../proofs/CyclicDifferenceCovers.lean) · [Verification note](../notes/CyclicDifferenceCovers.md)
