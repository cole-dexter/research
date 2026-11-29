# Verifying the width-seven recurrence theorem and supplementary certificates

[Journal-format PDF](../papers/bounded-displacement-recurrence-orders.pdf) · [LaTeX source](../papers/bounded-displacement-recurrence-orders.tex)

[arXiv-format PDF](../papers/arxiv/bounded-displacement-recurrence-orders.pdf) · [arXiv LaTeX source](../papers/arxiv/bounded-displacement-recurrence-orders.tex)

**Co-authors and owners** — Cole Dexter (@cole-dexter) and GPT 6.2 Astra

Lean proves Kotesovec’s width-seven prediction for OEIS A259780. The actual derangement counts have a monic rational recurrence of order 1,780 from zero, and every eventual rational recurrence has order at least 1,780. Widths eight and nine are supplementary results based on separate C++20 certificate checks and the written proof. [Width-seven theorem](https://github.com/cole-dexter/research/blob/fe8776954d1a3241a41415ef3e887142ca6f1a02/proofs/BoundedDisplacementMinimalSeven.lean#L26) · [Paper](../papers/bounded-displacement-recurrence-orders.md) · [Certificate files](../certificates/bounded-displacement)

## Reproduce the finite calculations

From the repository root, run the following in a POSIX shell. It regenerates the shifted-Hankel input by two different transfers and checks every coefficient of the Padé product modulo $x^{2d}$, followed by polynomial GCD. The first line of each certificate contains the coefficients of $P$, the second those of $Q$, both in ascending order.

```sh
set -eu
src=certificates/bounded-displacement
build=$(mktemp -d)
c++ -O3 -std=c++20 "$src/transfer.cpp" -o "$build/transfer"
c++ -O3 -std=c++20 "$src/paired_transfer.cpp" -o "$build/paired"
c++ -O3 -std=c++20 "$src/check_fraction.cpp" -o "$build/check"
for k in 7 8 9; do
  case "$k" in
    7) d=1780 ;;
    8) d=6563 ;;
    9) d=24566 ;;
  esac
  count=$((2*d+1))
  "$build/transfer" "$k" "$count" "$build/terms$k"
  "$build/paired" "$k" "$count" > "$build/check$k.txt"
  cmp "$build/terms$k" "$build/check$k.txt"
  "$build/check" "$build/terms$k" "$src/k$k-pade.txt" "$d"
done
```

The final nonzero Euclidean remainders are 65,128, 48,484 and 19,044. Each is a unit modulo 65,521. For an additional width-seven check, run the direct determinant computation in the same shell.

```sh
c++ -O3 -std=c++20 "$src/hankel.cpp" -o "$build/hankel"
"$build/hankel" "$build/terms7" 1780
```

Its output is 38,307 modulo 65,521. To regenerate a proposed certificate with NumPy, run `python3 "$src/pade.py" "$build/terms7" 1780 "$build/pade7.txt"` and compare that file with `k7-pade.txt`.

## Lean verification

The width-seven arithmetic module is self-contained in Lean 4.33.1 with its standard library. It packs all 16,384 mask coordinates in base $2^{24}$. Its 24 linked checkpoint theorems verify all 3,561 output residues of the packed transfer starting from the boundary state, comparing both the outputs and the frontier passed to the next block. A second packing in base $2^{64}$ holds the term list and the coefficients of $P,Q,U,V$. Kernel reduction verifies the modular product congruence, the Bézout identity $UP+VQ=1$ over the prime field, the degree and digit bounds, the numeric no-carry bound for 64-bit coefficient lanes, and trial-division residues through the square root of the modulus. The packed sequence and $P,Q$ values also agree byte-for-byte with the term generator and the text certificate when encoded as little-endian 64-bit residues. [Arithmetic module](../proofs/BoundedDisplacementSeven.lean)

The Mathlib theorem `BoundedDisplacement.pade_lower_bound_on_rational_order` takes a reduced Padé certificate over a finite field and a matching prefix of an integer sequence generated modulo that field by an injective finite-state transfer. It proves the degree lower bound for rational recurrences beginning at any finite index. The proof constructs a right inverse from trivial finite-field kernel, transports the determinant through the integer matrix, and repeats the modular observation window past the recurrence onset. The file also verifies the paper’s backward-recursion argument under a rational recurrence with nonzero constant coefficient. At width seven, `seven_pade` and `seven_coprime` prove the polynomial identities over the prime field. The theorem `seven_terms_are_derangement_counts` identifies the certified numerical terms with the permutation counts and supplies the remaining input to `width_seven_order_from_terms`. Widths eight and nine use the two C++ transfers and the independent verifier. [Hankel and rational-order proof](../proofs/BoundedDisplacementHankel.lean)

Run `LEAN_NUM_THREADS=1 lean -M 7200 proofs/BoundedDisplacementSeven.lean` in the repository root using Lean 4.33.1. To check the field-generic theorem, use `lake env lean /absolute/path/to/proofs/BoundedDisplacementHankel.lean` from a Mathlib checkout with the dependencies built. We used commit `0df444a360eaa60ab8c11dca51a86af692955474`. [Pinned Mathlib source](https://github.com/leanprover-community/mathlib4/tree/0df444a360eaa60ab8c11dca51a86af692955474)

The generated width-seven Lean file has SHA-256 `890fa2be50ab952c17c7883d06f96e75223a90d446fe92ba95ab8bc0d1c9ebbf`. Its full proof completed in one kernel run. The following commands regenerate the identical file from the width-seven term list produced above.

```sh
(cd "$src" && python3 generate_lean.py "$build/terms7" "$build/seven.lean")
cmp "$build/seven.lean" proofs/BoundedDisplacementSeven.lean
```

The all-width bijection `closedWalkEquivDerangement` and its cardinality theorem identify closed paths of the single-row bitmask transfer with bounded-displacement derangements. The Lean 4.33.1 axiom audit for both theorems reports `propext`, `Classical.choice` and `Quot.sound`. [Walks and permutations](../proofs/BoundedDisplacementWalks.lean)


The executable recurrence `transferCount k target n start` counts legal words by summing over first letters. At depth zero it tests equality with the target mask. The theorem `transferCount_eq_derangements` identifies its boundary-to-boundary value with the count of bounded-displacement derangements for all orders and widths. This theorem has the same three-axiom audit as the walk bijection. [Dynamic program and counting theorem](../proofs/BoundedDisplacementDP.lean)

`rowOperator_injective` proves injectivity on the full finite mask space at positive width. `iterate_rowOperator_count` identifies its iterates with the natural-number recurrence after reduction in a field. `derangement_pade_lower_bound` combines these results with the rational Hankel bound. Its certificate inputs refer directly to counts of bounded-displacement permutations. [Mask operator](../proofs/BoundedDisplacementInjective.lean) · [Derangement order theorem](../proofs/BoundedDisplacementOrder.lean)

The paired transfer has one quotient state for each unordered pair of equal-size unmatched masks. `Paired.orbit_card` gives the exact number of states. `Paired.traceEquivPermutation` identifies closed traces with permutations at all orders and widths, including zero. The characteristic polynomial of the quotient therefore gives an integral monic recurrence of degree $d_k$ from the first term. `derangement_upper_order` supplies the corresponding rational recurrence with leading coefficient one, in the same convention as the lower-bound theorem. The axiom audit for the orbit count, bijection and both recurrence statements reported only `propext`, `Classical.choice` and `Quot.sound`. [Paired transfer](../proofs/BoundedDisplacementPaired.lean) · [Bijection and recurrence](../proofs/BoundedDisplacementMatching.lean)

To replay the seven all-width modules, set `MATHLIB_DIR` to the absolute path of a checkout of the pinned Mathlib commit with its dependencies built. Starting in the research repository, the following commands put the compiled local modules in a temporary directory on Lean's search path.

```sh
set -eu
module_dir=$(mktemp -d)
mathlib_path=$(cd "$MATHLIB_DIR" && lake env printenv LEAN_PATH)
lean_bin=$(cd "$MATHLIB_DIR" && lake env which lean)
(
  cd proofs
  export LEAN_PATH="$module_dir:$mathlib_path"
  for suffix in Walks DP Injective Hankel Order Paired Matching; do
    module="BoundedDisplacement$suffix"
    "$lean_bin" -DwarningAsError=true -o "$module_dir/$module.olean" "$module.lean"
  done
)
```

## Width-seven arithmetic and observation modules

`seven_pade` and `seven_coprime` decode the packed integers into polynomials over the prime field, prove that no convolution carries cross coefficient lanes, and certify divisibility by $X^{3560}$ and coprimality. `width_seven_order_from_terms` specializes the rational lower bound to 1,780. [Polynomial arithmetic](../proofs/SevenPolynomial.lean) · [Specialization](../proofs/SevenOrder.lean)

`seven_checked_prefix` joins the 24 individual checkpoints into one proof over the full 3,561-term prefix. `advance_seven_lane` proves each of the 16,384 output lanes equals its explicit incoming sum modulo 65,521. `seven_outputs_of_adjoint` proves that one-step adjointness with the ordinary row transfer suffices to identify all prefix entries with the actual derangement counts. [Checkpoints](../proofs/BoundedDisplacementCheckpoints.lean) · [Lane interpretation](../proofs/PackedSimulation.lean) · [Observation theorem](../proofs/BoundedDisplacementObservation.lean)

Using the same temporary module directory and Mathlib path as above, run the following from the repository root.

```sh
(
  cd proofs
  export LEAN_PATH="$module_dir:$mathlib_path"
  export LEAN_NUM_THREADS=1
  for module in BoundedDisplacementSeven PackedPolynomial ConvolutionBound SevenPolynomial SevenOrder \
      BoundedDisplacementCheckpoints PackedCompaction PackedIncoming PackedReduction PackedSimulation \
      BoundedDisplacementObservation PackedEdges PackedAdjoint BoundedDisplacementMinimalSeven; do
    "$lean_bin" -M 7200 -DwarningAsError=true -o "$module_dir/$module.olean" "$module.lean"
  done
)
```

`predMask_eq_some_iff` identifies the predecessor for every offset and `advance_seven_adjoint` proves the missing one-step equality. The final declaration `BoundedDisplacement.width_seven_minimal_rational_order` joins this numerical lower bound to the exact monic upper bound for the permutation sequence. The following re-import prints its complete transitive axiom list. Lean 4.33.1 reports `propext`, `Classical.choice` and `Quot.sound`. [Complete theorem](../proofs/BoundedDisplacementMinimalSeven.lean)

```sh
cat > "$module_dir/Audit.lean" <<'EOF'
import BoundedDisplacementMinimalSeven
#print axioms BoundedDisplacement.width_seven_minimal_rational_order
EOF
LEAN_PATH="$module_dir:$mathlib_path" "$lean_bin" "$module_dir/Audit.lean"
```
