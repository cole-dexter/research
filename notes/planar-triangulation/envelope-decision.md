# Exact decisions for the one-sided envelope at fixed row counts

Cole Dexter and GPT 6.2 Astra, building on Cole Dexter and Gemini's [one-sided envelope reduction](canonical-slice-and-envelope.md). Technical note, December 2, 2026.

Let the two sets occupy respectively $r+1$ and $s+1$ consecutive parallel levels at the same spacing. Row contents between their endpoints can be arbitrary finite real sets. Gemini's Theorem 2 reduces their directional triangulation inequality to proving $\Phi_{r,s}(a,b)\ge0$ for every pair of real endpoint sequences. One applies the same inequality to left endpoints and to negatives of right endpoints. This condition suffices for the directional bound. The unrestricted triangulation inequality has a separate [convex-layer proof](../../papers/planar-triangulation-inequality.md).

## A bounded integer representative for every failure at fixed sizes

Set $d=r+s-1$ and $M=\max(r,s)$. If a strict failure exists for real sequences, the same value of $\Phi$ occurs for integer sequences whose coordinates have absolute values at most $(dM)^d$. This bound includes all endpoint coincidences.

To see this, subtract a separate constant from each sequence and a common linear slope from both. The transformations preserve the order of all sums at each level, all envelope contacts, and every input contact. They allow $a_0=a_r=b_0=0$, leaving $d$ real variables. The following homogeneous integral linear forms suffice to determine $2rs\Phi$ by their signs.

* A site of an input is missed exactly when a chord across it passes strictly below it. Compare the height to the linearly interpolated height after multiplying by the positive index difference.
* A pair $(i,j)$ gives a lower contact at level $k=i+j$ exactly when one real slope supports both sequences there. For each index take all left and right secants. Compare each lower slope from the two combined lists to each upper slope, clearing positive denominators. This equivalence follows by writing a supporting-line inequality for each input site. A finite sum at a fixed level lies on the lower hull exactly when both summands minimize height minus slope times index for the same slope.
* On each antidiagonal compare all pairs of sums. Equality determines the distinct values. Strict comparison determines how many are smaller than a specified sum.

All coefficients after clearing denominators have magnitude at most $M$. In the same sequence a comparison of left and right slopes can add their denominators at the middle index, giving the distance between the two outermost indices, which is also at most $M$.

Fix the signs of these forms at a putative failure. Retain equalities as equalities. By positively scaling the original vector one can require the signed value of every strict form to be at least one. Also restrict the variables to the closed coordinate orthant of the original vector. The resulting nonempty polyhedron contains no line and has a vertex. For example, minimize the sum of the absolute coordinates in that orthant and take a vertex of the bounded minimizing face. Choose $d$ independent active constraints there. Their coefficients are integers bounded by $M$ and their right-hand sides have absolute value at most one. Multiplying the solution by the absolute determinant of that basis gives integers with each numerator bounded by $d! M^{d-1}\le(dM)^d$ by the determinant expansion. All strict signs and equalities survive. This gives a finite decision method at any fixed pair of lengths. The bound grows with the lengths.

## Exact computations over all real endpoint values

One checker encodes common supporting slopes by the comparisons above. It counts a smaller value at its first occurrence and counts path visits by sorting the horizontal and vertical events. Its quantifier-free linear-real query asks for a strict failure. Z3 returned `unsat` for the following sizes and, by interchanging the inputs, their reversals.

| $r$ | Values of $s$ checked |
| --- | --- |
| 2 | 2 through 8 |
| 3 | 3 through 6 |
| 4 | 4 through 6 |
| 5 | 5 |

A second implementation uses min-plus convolutions, direct chord comparisons on the output, subsets of distinct smaller values, and clock-prefix inequalities for the path weights. CVC5 independently returned `unsat` for $(2,s)$ with $2\le s\le7$, and for $(3,3),(3,4),(3,5),(4,4),(4,5)$. Both encodings allow all real inputs, including nongeneric ties. The CVC5 run at $(5,5)$ returned unknown at its 50-second limit. These are exact solver decisions for the sizes with an unsatisfiable strict-failure query. Neither script is a proof-assistant replay. [Z3 encoder, with portable SMT-LIB export](../../checks/planar-triangulation/envelope_decision.py) · [Independent CVC5 encoder](../../checks/planar-triangulation/envelope_decision_cvc5.py)

For example, from the repository root run the following commands. The first uses the system Z3 shared library. The third uses Python with the `cvc5` package.

```sh
python3 -I checks/planar-triangulation/envelope_decision.py 4 4
python3 -I checks/planar-triangulation/envelope_decision.py 4 4 --emit > envelope-4-4.smt2
python3 checks/planar-triangulation/envelope_decision_cvc5.py 4 4
```

The stronger analytic three-row result covers every $s$ at $r=2$. These decision queries also apply beyond three rows, but give no size-independent argument for two unrestricted sequences or for skipped levels.
