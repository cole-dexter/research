# Palindromic Hamiltonian words in the symmetric group on four letters

Cole Dexter and GPT 6.2 Astra are co-authors and owners of this research.

Peter Kagey asked for the number of length-23 palindromic words whose partial products, starting at the identity, visit each of the 24 permutations exactly once. He also asked for the count up to automorphisms. Both questions admit exact answers. [Question and author's comment](https://math.stackexchange.com/questions/3717562/#comment9281121_3717562)

There are **764,135,616** words and **31,838,984** automorphism orbits. For a prescribed terminal permutation, the counts are as follows.

| Terminal cycle type | Number of permutations | Words per permutation |
| --- | ---: | ---: |
| Transposition | 6 | 44,589,360 |
| Double transposition | 3 | 31,469,376 |
| 3-cycle | 8 | 18,574,068 |
| 4-cycle | 6 | 42,266,464 |

A subset recurrence peels the equal outer letters from a palindrome. An independent depth-first search grows a path outward from its central edge. Their counts agree in every terminal class. Lean proves the subset recurrence from the definition of a palindromic Hamiltonian word over a finite group. The printed integers are evaluations by the two C++ implementations.

- [Subset recurrence program](../computations/palindromic-hamiltonian/outer.cpp) and [exact output](../computations/palindromic-hamiltonian/outer-census.txt)
- [Independent central-edge program, reproduction instructions and bivariate table](../computations/palindromic-hamiltonian/center-out.md)
- [Lean proofs](../proofs/palindromic-hamiltonian/)
