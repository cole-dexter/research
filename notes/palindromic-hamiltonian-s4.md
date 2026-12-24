# Palindromic Hamiltonian words in the symmetric group on four letters

Cole Dexter and GPT 6.2 Astra are co-authors and owners of this research. [Research pull request](https://github.com/cole-dexter/research/pull/15)

Peter Kagey asked for the number of length-23 palindromic words whose partial products, starting at the identity, visit each of the 24 permutations exactly once. He also asked for the count up to automorphisms. Both questions admit exact answers. [Question and author's comment](https://math.stackexchange.com/questions/3717562/#comment9281121_3717562)

There are **764,135,616** words and **31,838,984** automorphism orbits. For a prescribed terminal permutation, the counts are as follows.

| Terminal cycle type | Number of permutations | Words per permutation |
| --- | ---: | ---: |
| Transposition | 6 | 44,589,360 |
| Double transposition | 3 | 31,469,376 |
| 3-cycle | 8 | 18,574,068 |
| 4-cycle | 6 | 42,266,464 |

A subset recurrence peels the equal outer letters from a palindrome. An independent depth-first search grows a path outward from its central edge. Their counts agree in every terminal class. Lean proves the subset recurrence from the definition of a palindromic Hamiltonian word over a finite group. Lean also certifies the numerical evaluation and proves both cardinalities. The middle-edge C++ enumeration additionally gives the joint distribution of middle-letter and terminal cycle types.

- [Subset recurrence program](../computations/palindromic-hamiltonian/outer.cpp) and [exact output](../computations/palindromic-hamiltonian/outer-census.txt)
- [Independent central-edge program, reproduction instructions and bivariate table](../computations/palindromic-hamiltonian/center-out.md)
- [Lean proofs](../proofs/palindromic-hamiltonian/)

## Manuscripts

The joint research edition lists Cole Dexter and GPT 6.2 Astra as authors. The separate arXiv-format manuscript lists Cole Dexter as its author and includes a full AI-contribution statement.

- [Accessible paper text](../papers/palindromic-hamiltonian-s4.md) and [alphaXiv record](https://www.alphaxiv.org/abs/2611.palindromic-hamiltonian-words-symmetric-group) · [DOI (v2)](https://doi.org/10.5281/zenodo.25615543)
- [Joint manuscript (PDF)](../papers/palindromic-hamiltonian-s4.pdf) and [LaTeX](../papers/palindromic-hamiltonian-s4.tex)
- [Sole-author manuscript (PDF)](../papers/arxiv/palindromic-hamiltonian-s4.pdf) and [standalone LaTeX](../papers/arxiv/palindromic-hamiltonian-s4.tex)

## Replaying the computations

From the root of this repository, run the following commands with a C++20 compiler. The outside-in program allocates approximately 256 MiB for its memoization tables.

```sh
cd computations/palindromic-hamiltonian
c++ -O3 -std=c++20 -Wall -Wextra -Werror -pedantic outer.cpp -o /tmp/s4-outer
c++ -O3 -std=c++20 -Wall -Wextra -Werror -pedantic center_out.cpp -o /tmp/s4-center
/tmp/s4-outer > /tmp/s4-outer.txt
/tmp/s4-center 4 > /tmp/s4-center.txt
diff -u outer-census.txt /tmp/s4-outer.txt
diff -u census.txt /tmp/s4-center.txt
```

## Lean replay

The commands below rebuild the original structural proofs. To replay the numerical certificate, run the accompanying script in a pinned Lean environment as described in its guide. The unpacker generates the final module and its inputs. [Certificate replay guide](../proofs/palindromic-hamiltonian/certificate/README.md) · [Replay script](../proofs/palindromic-hamiltonian/certificate/replay.sh) · [Unpacker](../proofs/palindromic-hamiltonian/certificate/unpack.py)

The development uses Lean 4.33.1 and Mathlib commit `0df444a360eaa60ab8c11dca51a86af692955474`. With a built Mathlib checkout at that revision, set `pal_sources` to this repository's absolute `proofs/palindromic-hamiltonian` path. From the Mathlib checkout run the following command. The resulting object files and axiom audit stay in the temporary directory printed at the end.

```sh
export pal_sources
lake env bash -eu -c '
  build_dir=$(mktemp -d)
  cp "$pal_sources"/*.lean "$build_dir/"
  cd "$build_dir"
  export LEAN_PATH="$PWD:$LEAN_PATH"
  for m in PalindromeCount PalTranslations PalindromeRigidity AutS4 PalOrbits
  do lean -DwarningAsError=true -o "$m.olean" "$m.lean"
  done
  lean -DwarningAsError=true Audit.lean
  echo "$build_dir"
'
```

`PalindromeCount` proves that the scalar recurrence counts exactly the words satisfying the definition. `PalTranslations` proves its specialization to the 23-step question for permutations of four points, as well as invariance of the walks under left translation and simultaneous automorphisms. `PalindromeRigidity` and `AutS4` prove trivial stabilizers and the automorphism group order. `PalOrbits` identifies the actual set of word orbits with a cardinality equal to the same finite sum divided by 24. The numerical certificate contains 295,796 recurrence states. Its checker verifies every eligible outer letter, the symmetry relating the corresponding child state, and the sum of the child counts. A one-letter state contributes one. Each link points to an earlier state, so the row checks prove the semantic count of every root. Weighting the four full-group roots by their terminal class sizes gives the total.

In the module `PacketAll`, `PalindromeHamiltonian.Certificate.Data.s4_hamiltonian_decimal` proves that `(hamiltonWords (G := FourLetters) 11).card = 764135616`. The parameter 11 gives a word of length 23. The theorem `PalindromeHamiltonian.Certificate.Data.s4_orbit_decimal` proves that `Nat.card (WordOrbits FourLetters 11) = 31838984`. The separate middle-letter cross-tabulation comes from the C++ enumeration.
