# Reproducing the bounded-displacement certificates

**Co-authors and owners** — Cole Dexter (@cole-dexter) and GPT 6.2 Astra

The paper determines the minimum rational recurrence orders for OEIS A259780, A259781 and A259782. Each numerical lower bound is independently checkable with a C++20 compiler. The paper proves how the finite arithmetic implies minimality for derangements, including eventual recurrences. [Paper](../papers/bounded-displacement-recurrence-orders.md) · [Certificate files](../certificates/bounded-displacement) · [Research PR 5](https://github.com/cole-dexter/research/pull/5)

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

The Mathlib theorem `BoundedDisplacement.hankel_kernel_trivial` proves over any field that the degree, Padé congruence and coprimality conditions force every vector in the kernel of the actual coefficient Hankel matrix to vanish. It invokes the auxiliary polynomial lemma `no_short_hankel_relation`. The paper supplies the correspondence between permutations and the transfers, the interpretation of the packed arithmetic as field identities, and the linear-algebra deduction of exact rational recurrence order. The arithmetic at widths eight and nine was independently checked by the two C++ transfers and the C++ verifier. [Polynomial theorem](../proofs/BoundedDisplacementHankel.lean)

Run `LEAN_NUM_THREADS=1 lean -M 7200 proofs/BoundedDisplacementSeven.lean` in the repository root using Lean 4.33.1. To check the field-generic theorem, use `lake env lean /absolute/path/to/proofs/BoundedDisplacementHankel.lean` from a Mathlib checkout with the dependencies built. We used commit `0df444a360eaa60ab8c11dca51a86af692955474`. [Pinned Mathlib source](https://github.com/leanprover-community/mathlib4/tree/0df444a360eaa60ab8c11dca51a86af692955474)

The generated width-seven Lean file has SHA-256 `890fa2be50ab952c17c7883d06f96e75223a90d446fe92ba95ab8bc0d1c9ebbf`. Its full proof completed in one kernel run. The following commands regenerate the identical file from the width-seven term list produced above.

```sh
(cd "$src" && python3 generate_lean.py "$build/terms7" "$build/seven.lean")
cmp "$build/seven.lean" proofs/BoundedDisplacementSeven.lean
```
