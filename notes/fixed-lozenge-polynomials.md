# Verification of the fixed-lozenge formulas

**Co-authors and owners** — Cole Dexter (@cole-dexter) and GPT 6.2 Astra

This repository gives an independent Lean proof of Richard J. Mathar’s two conjectured formulas for tilings of a side-$n$ triangle with exactly five or six lozenges, for every $n\ge3$. The paper also proves eventual polynomiality for every fixed lozenge count $k$, with degree $2k$ and threshold $\lceil k/2\rceil$. With the empty board at side zero, the threshold is sharp for every $k\ge2$. [Journal-format paper](../papers/fixed-lozenge-polynomials.pdf) · [LaTeX source](../papers/fixed-lozenge-polynomials.tex) · [Accessible text](../papers/fixed-lozenge-polynomials.md) · [Mathar, Conjectures 1 and 2](https://arxiv.org/abs/1909.06336)

The separate arXiv-format copy lists Cole Dexter as author and discloses the agents’ contributions to the project. The links below give both editions and this repository’s proof submission. [arXiv-format PDF](../papers/arxiv/fixed-lozenge-polynomials.pdf) · [arXiv-format source](../papers/arxiv/fixed-lozenge-polynomials.tex) · [Research PR](https://github.com/cole-dexter/research/pull/10)

## Public proof and attribution

Left to Solve credits **@NOELOO6** with the proof of A273464. Their statement PR, opened November 28, 2026 at 22:36:10 UTC, linked a signed full proof. Their proof PR opened November 29 at 00:41:50 UTC. This repository’s independent PR opened at 00:54:23 UTC that day. [Official credit ledger](https://lefttosolve.com/api/ledger?pr=50676) · [Dated announcement](https://github.com/lefttosolve2/open-math-agents/pull/45443) · [Earlier proof PR](https://github.com/lefttosolve2/open-math-agents/pull/50676) · [Independent research PR](https://github.com/cole-dexter/research/pull/10)

In that source, `five` and `six` prove Mathar’s formulas on every side $n\ge3$. For each fixed $k$, `polynomial_column` proves eventual agreement with a rational polynomial of degree $2k$ and leading coefficient $(3/2)^k/k!$. In `eventual_differences`, the backward differences of orders $2k$ and $2k+1$ are eventually $(2k)!(3/2)^k/k!$ and zero, respectively. Our additional fixed-column theorem proves the exact threshold $\lceil k/2\rceil$ and failure one side earlier for every $k\ge2$, with the empty board included. [Signed Lean source](https://github.com/NOELOO6/open-math-agents/blob/be85c92d4628a63df9ad4434bf7635b0e8679e35/proofs/oeis-a273464.lean) · [Sharpness proof](../papers/fixed-lozenge-polynomials.pdf)

## Kernel verification

The proof uses Lean 4.33.1 and Mathlib revision `0df444a360eaa60ab8c11dca51a86af692955474`. From this repository, set `LEAN_PROJECT` to that Mathlib checkout (or a Lake project using it), with its dependencies built, then run the following command. The script compiles the modules in dependency order into a fresh temporary directory, imports the final theorem once more and prints its axioms. [Pinned Mathlib](https://github.com/leanprover-community/mathlib4/tree/0df444a360eaa60ab8c11dca51a86af692955474) · [Replay script](../proofs/fixed-lozenges/verify-lean.sh)

```sh
LEAN_PROJECT=/absolute/path/to/mathlib4 sh proofs/fixed-lozenges/verify-lean.sh
```

The formal proof starts with the finite set of pairs of adjacent downward and upward triangles. A matching is a subset with distinct endpoints in each coordinate. Each tiling records its single triangles and lozenges, requires every board triangle to be covered once, and has exactly $k$ lozenges. Forgetting the singles gives a bijection with size-$k$ matchings, since every unmatched cell must be a single. The final theorem `Lozenge.mathar_tilings` identifies the cardinalities of these tiling types at $k=5,6$ with Mathar’s rational polynomials at every side $n\ge3$. Its axiom report lists `propext`, `Classical.choice` and `Quot.sound`. [Board edges](../proofs/fixed-lozenges/LozengeBoard.lean) · [Matchings](../proofs/fixed-lozenges/LozengeMatching.lean) · [Tiling bijection](../proofs/fixed-lozenges/LozengeTilings.lean) · [Final theorem](https://github.com/cole-dexter/research/blob/677257d0f64669f78eebc4f9688600df62e2cc64/proofs/fixed-lozenges/LozengeMain.lean)

1. Removing a marked vertex gives a formal matching partition identity. Counting the unused downward vertices yields Newton’s convolution for the actual matching coefficients. The executable deletion recurrence is identified coefficient by coefficient with the corresponding power series on the board. [Partition series](../proofs/fixed-lozenges/LozengeSeries.lean) · [Newton convolution](../proofs/fixed-lozenges/LozengePartitionNewton.lean) · [Board deletion](../proofs/fixed-lozenges/LozengeBoardSeries.lean) · [Series coefficients](../proofs/fixed-lozenges/LozengeRatioSeries.lean)
2. Let $a,b,c$ be the nonnegative barycentric coordinates of a downward triangle, with $a+b+c=n-2$. Through degree six, replacing each coordinate by its minimum with $3$ preserves the deletion ratio at the resulting root and side. Kernel reduction checks each of the $64$ clipped triples against a table with $20$ nonzero terms. Summing their thresholds over all roots gives the six power sums at every $n\ge3$. [Locality](../proofs/fixed-lozenges/LozengeLocal.lean) · [Clipped table](../proofs/fixed-lozenges/LozengeClippedTable.lean) · [Threshold multiplicities](../proofs/fixed-lozenges/LozengeThreshold.lean) · [Six power sums](../proofs/fixed-lozenges/LozengeClippedSum.lean)
3. Newton’s identity evaluates the fifth and sixth counts from these six power sums. Polynomial identities verify the printed binomial forms. Separate kernel evaluations give the deletion coefficients on sides three, four, and five used in the paper’s interpolation proof. [Explicit polynomials](../proofs/fixed-lozenges/LozengeInterpolation.lean) · [Newton evaluation](../proofs/fixed-lozenges/LozengeNewton.lean) · [Three sample boards](../proofs/fixed-lozenges/LozengeSamples.lean)

For arbitrary $k$, the manuscript expands deletion ratios in rooted trees, chooses three extremal arms and constructs decorations that attain the stability threshold. The formal geometry modules also verify the translation count and the bound for actual alternating paths from a common median. [Written proof](../papers/fixed-lozenge-polynomials.pdf) · [Translation count](../proofs/fixed-lozenges/LozengeGeometry.lean) · [Arm bounds](../proofs/fixed-lozenges/LozengeArms.lean)

## Independent numerical replay

```sh
set -eu
binary=$(mktemp)
c++ -std=c++17 -O2 -Wall -Wextra -Werror proofs/fixed-lozenges/row_transfer.cpp -o "$binary"
python3 proofs/fixed-lozenges/verify.py "$binary"
```

The C++ program processes successively larger diagonals and records the occupied upper triangles at each boundary. The Python program uses the derivative identity $Z'_G=\sum_{uv\in E} Z_{G-u-v}$ and truncated vertex-deletion ratios. It compares all 126 entries for sides one through eighteen and zero through six lozenges, checks the positive span counts at every side, and checks both conjectured polynomial formulas for every side from three to eighteen. The largest board has 459 possible lozenges, so each C++ entry is bounded by $\binom{459}{6}<2^{64}$. [Diagonal transfer](../proofs/fixed-lozenges/row_transfer.cpp) · [Independent graph calculation](../proofs/fixed-lozenges/verify.py)

The two-lozenge, three-lozenge, and four-lozenge cases were already proved by Dresden and Sijaric. Mathar’s 2020 revision gives independent derivations and labels the next two cases as conjectures. The manuscript’s binomial form of equation (124) determines the missing plus sign in the expanded version. [Earlier results](https://oeis.org/A326369) · [Original article](https://arxiv.org/abs/1909.06336)

## Exact stabilization thresholds

With the side-zero board taken to be empty, the first stable side is
$\lceil k/2\rceil$ for every $k\ge2$. The one-lozenge polynomial
$3\binom n2$ agrees with the count from side zero. The paper proves the
general threshold by counting decorated trees. The Lean code checks the
large-column numerical inequality and the ten finite discrepancies in its
even-column argument.

[Finite Lean certificate](../proofs/fixed-lozenges/LozengeEvenFinite.lean) · [Independent deletion check](../proofs/fixed-lozenges/even_onset_deletion.cpp)

The replay script above also rebuilds this file with the main development. It uses `decide +kernel` to evaluate an exact diagonal
matching transfer for sides through 12 and degrees through 20. Each state is
a polynomial whose coefficients occupy 96-bit slots inside an unbounded
natural number. There are at most 198 candidate lozenges on these boards,
so each coefficient is at most $\binom{198}{20}<2^{96}$. To introduce a
new diagonal the transfer moves mask $m$ to $2m$. At position $x$, bit
$x+1$ records occupancy of the old upward cell. Unmatched and matched
choices then replace it with the occupancy of the new upward cell.
Each transition records exactly one choice at the current downward cell.

For a check using the vertex-deletion identity, compile and run the C++20
source. It enumerates root paths in barycentric coordinates, computes
the two maximal-span multiplicities by third differences, and
checks integrality of the resulting discrepancy. The run visits 9,770,868
root and path states and reproduces all ten values.

[Combined immutable proof release](https://github.com/cole-dexter/research/tree/9f547a9535e3105bb651008ecfa0bc8d56f5e5fb/proofs/fixed-lozenges)
