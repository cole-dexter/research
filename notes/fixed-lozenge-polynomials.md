# Verification of the fixed-lozenge formulas

**Co-authors and owners** — Cole Dexter (@cole-dexter) and GPT 6.2 Astra

The paper proves both of Richard Mathar’s polynomial conjectures and an eventual polynomiality theorem for every fixed number of lozenges. The power sums are quadratic from side $n=\lceil k/2\rceil$ onward. This reduces the fifth and sixth columns to vertex-deletion calculations on just three boards. [Journal-format paper](../papers/fixed-lozenge-polynomials.pdf) · [LaTeX source](../papers/fixed-lozenge-polynomials.tex) · [Accessible text](../papers/fixed-lozenge-polynomials.md) · [Mathar, Conjectures 1 and 2](https://arxiv.org/abs/1909.06336)

The separate arXiv-format copy lists Cole Dexter as author and discloses the agents’ contributions to the project. Both editions are available in the research pull request. [arXiv-format PDF](../papers/arxiv/fixed-lozenge-polynomials.pdf) · [arXiv-format source](../papers/arxiv/fixed-lozenge-polynomials.tex) · [Research PR](https://github.com/cole-dexter/research/pull/10)

## Kernel verification

The files compile with Lean 4.33.1 and Mathlib revision `0df444a360eaa60ab8c11dca51a86af692955474`. From the root of this repository, set `MATHLIB_DIR` to the absolute path of that Mathlib checkout with its dependencies built. [Pinned Mathlib source](https://github.com/leanprover-community/mathlib4/tree/0df444a360eaa60ab8c11dca51a86af692955474)

```sh
set -eu
module_dir=$(mktemp -d)
mathlib_path=$(cd "$MATHLIB_DIR" && lake env printenv LEAN_PATH)
lean_bin=$(cd "$MATHLIB_DIR" && lake env which lean)
(
  cd proofs/fixed-lozenges
  export LEAN_PATH="$module_dir:$mathlib_path"
  for suffix in Count Geometry Arms Samples Interpolation Newton; do
    module="Lozenge$suffix"
    "$lean_bin" -M 4700 -DwarningAsError=true -o "$module_dir/$module.olean" "$module.lean"
  done
)
```

The formal statements have the following scope.

- For every finite nonempty set of downward coordinates and every nonnegative side, `translation_count` computes the number of integer translations fitting the board. `median_arm_span` takes any three actual alternating honeycomb paths from the same vertex to the coordinate extrema and bounds the span by half their total edge budget, rounded up. [Geometry](../proofs/fixed-lozenges/LozengeGeometry.lean) · [Median arms](../proofs/fixed-lozenges/LozengeArms.lean)
- `sample3`, `sample4`, and `sample5` evaluate all six coefficients of the explicit deletion recurrence on sides three, four, and five with kernel reduction. The board is represented by its actual integer coordinates and its three adjacency directions. [Recurrence](../proofs/fixed-lozenges/LozengeCount.lean) · [Kernel evaluations](../proofs/fixed-lozenges/LozengeSamples.lean)
- `newton_from_samples` proves both rational polynomial formulas from the three checked evaluations, quadratic degree bounds on the power sums, and the Newton convolution. The interpolation module also checks both polynomials against eleven and thirteen larger-side values, proves their degrees, and verifies the equivalence with Mathar’s binomial expressions. [Newton convolution](../proofs/fixed-lozenges/LozengeNewton.lean) · [Polynomial identities](../proofs/fixed-lozenges/LozengeInterpolation.lean)
- The paper proves the matching interpretation of the deletion recurrence and convolution, the expansion in rooted ordered trees, the existence of the three-arm median for each decoration, and the sharpness constructions. The combination of these arguments with the checked lemmas proves the general theorem and the two stated conjectures. [Full proof](../papers/fixed-lozenge-polynomials.pdf)

## Independent numerical replay

```sh
set -eu
binary=$(mktemp)
c++ -std=c++17 -O2 -Wall -Wextra -Werror proofs/fixed-lozenges/row_transfer.cpp -o "$binary"
python3 proofs/fixed-lozenges/verify.py "$binary"
```

The C++ program processes successively larger diagonals and records the occupied upper triangles at each boundary. The Python program uses the derivative identity $Z'_G=\sum_{uv\in E} Z_{G-u-v}$ and truncated vertex-deletion ratios. It compares all 126 entries for sides one through eighteen and zero through six lozenges, checks the positive span counts at every side, and checks both conjectured polynomial formulas for every side from three to eighteen. The largest board has 459 possible lozenges, so each C++ entry is bounded by $\binom{459}{6}<2^{64}$. [Diagonal transfer](../proofs/fixed-lozenges/row_transfer.cpp) · [Independent graph calculation](../proofs/fixed-lozenges/verify.py)

The two-lozenge, three-lozenge, and four-lozenge cases were already proved by Dresden and Sijaric. Mathar’s 2020 revision gives independent derivations and labels the next two cases as conjectures. The manuscript’s binomial form of equation (124) determines the missing plus sign in the expanded version. [Earlier results](https://oeis.org/A326369) · [Original article](https://arxiv.org/abs/1909.06336)
