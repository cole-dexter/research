# Five 15-mark cyclic difference covers

[Download the PDF](../papers/five-cyclic-difference-covers.pdf) · [LaTeX source](../papers/five-cyclic-difference-covers.tex)

**arXiv manuscript copy (Cole Dexter)** · [PDF](../papers/arxiv/five-cyclic-difference-covers.pdf) · [LaTeX source](../papers/arxiv/five-cyclic-difference-covers.tex)

**Co-authors and owners** Cole Dexter (@cole-dexter) and GPT 6.2 Astra

Let Δ(n) denote the minimum number of marks in a subset D of the cyclic group of order n such that D − D contains every residue. We give 15-mark covers for n = 164, 165, 167, 169 and 171. In each case our witness uses one fewer mark than the corresponding entry in Appendix A of Adam Savard’s 2015 thesis. [Savard, *Difference Covers*](https://adamsavard.com/static/html/UndergradThesis.pdf)

## Constructions

Represent the cyclic group by the residues from 0 to n − 1. Each row gives the entire set. To use the table, subtract two entries in the same row and reduce the result modulo n.

| n | Set of marks |
|---:|---|
| 164 | 2, 20, 28, 51, 57, 66, 71, 87, 90, 131, 132, 134, 144, 148, 159 |
| 165 | 3, 13, 15, 18, 58, 63, 75, 81, 94, 119, 127, 128, 141, 148, 152 |
| 167 | 4, 32, 58, 62, 70, 83, 103, 105, 116, 123, 132, 133, 139, 142, 147 |
| 169 | 1, 2, 3, 6, 13, 22, 31, 39, 44, 66, 100, 117, 123, 132, 146 |
| 171 | 0, 1, 4, 16, 38, 43, 57, 64, 85, 95, 114, 139, 152, 163, 169 |

The sets for 169 and 171 are invariant under multiplication by 22 and 4 respectively. These two witnesses came from searching unions of multiplier orbits. For the other three rows we varied one mark at a time, scoring each trial set by the number of unrepresented cyclic distances between 1 and ⌊n/2⌋. Both orders of subtraction are available, so a score of zero suffices.

## Verification and bounds

For each row the Lean theorem asserts that the displayed list has the stated length, has distinct entries and contains two marks x and y with x − y = r for every r of type `Fin n`. The proof of `checkCover_sound` converts a successful finite search into those witnesses. The five closed computations use kernel reduction with the standard library in Lean 4.33.1. The axiom audit for each theorem listed only `propext` and `Quot.sound`.

The Lean theorem `countingBound` proves that a k-element set can represent at most k(k − 1) + 1 residues. It lists one zero and the differences of all pairs of distinct marks. The theorem `atLeastFourteen` then rules out k ≤ 13 for every modulus above 157. Consequently Δ(n) is either 14 or 15 in all five cases, on the evidence of counting and the constructions here. Determining the exact values requires ruling out or constructing a set at the smaller size. Both counting lemmas use only `propext`, `Classical.choice` and `Quot.sound`.

Pegg’s 2025 list gives 14-mark covers at orders 144, 145, 147 and 148. Kamenetsky also gives a 15-mark cover at order 176. A witness at one order need not cover another because subtraction uses the specified modulus. [Pegg’s table](https://mathoverflow.net/a/498280) · [Kamenetsky’s construction](https://math.stackexchange.com/a/5087376)

Wiedemann’s exhaustive table for cyclic groups ends at 133. Haanpää independently computed minimum difference covers of all finite abelian groups of orders through 127. Banakh and Gavrylkiv give broader results on Δ(n) and its asymptotics. [Haanpää, *Minimum Sum and Difference Covers of Abelian Groups*](https://cs.uwaterloo.ca/journals/JIS/VOL7/Haanpaa/haanpaa.html) · [Banakh and Gavrylkiv, *Difference Bases in Cyclic Groups*](https://arxiv.org/abs/1702.02631)

To reproduce the kernel check from the repository root with Lean 4.33.1, run `lean -DwarningAsError=true proofs/CyclicDifferenceCovers.lean`. An independent enumeration of the ordered differences recovered respectively 164, 165, 167, 169 and 171 distinct residues. [Lean proof](../proofs/CyclicDifferenceCovers.lean)

[Research pull request](https://github.com/cole-dexter/research/pull/3)
