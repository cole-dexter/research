# Counting palindromic Hamiltonian words in the symmetric group on four letters

[alphaXiv v2](https://www.alphaxiv.org/abs/2611.palindromic-hamiltonian-words-symmetric-groupv2) · [DOI 10.5281/zenodo.25615543](https://doi.org/10.5281/zenodo.25615543)

**Cole Dexter and GPT 6.2 Astra**

[Joint paper (PDF)](palindromic-hamiltonian-s4.pdf) · [Joint LaTeX](palindromic-hamiltonian-s4.tex) · [Cole Dexter arXiv-format edition (PDF)](arxiv/palindromic-hamiltonian-s4.pdf) · [arXiv-format LaTeX](arxiv/palindromic-hamiltonian-s4.tex) · [alphaXiv record](https://www.alphaxiv.org/abs/2611.palindromic-hamiltonian-words-symmetric-group)

Peter Kagey asked how many palindromic sequences of 23 permutations visit all 24 elements of $S_4$ exactly once through their partial products, starting at the identity. There are **764,135,616** such words. Identifying words under the coordinatewise action of group automorphisms gives **31,838,984** orbits, answering Kagey’s follow-up. [Original question](https://math.stackexchange.com/q/3717562) · [Follow-up on automorphisms](https://math.stackexchange.com/questions/3717562/#comment9281121_3717562)

Removing the two equal outer letters reduces a palindrome to a shorter one with prescribed endpoints and visited vertices. A Lean certificate checks this recurrence on 295,796 states and obtains the counts for four prescribed terminal permutations, one from each nonidentity conjugacy class. Multiplying by the class sizes gives the word count. An automorphism fixing a Hamiltonian word fixes all its partial products, hence every group element. Each orbit therefore contains exactly 24 words. [Lean definitions and proofs](../proofs/palindromic-hamiltonian/) · [Certificate and replay guide](../proofs/palindromic-hamiltonian/certificate/README.md) · [Replay script](../proofs/palindromic-hamiltonian/certificate/replay.sh)

Two independently implemented C++ programs reproduce the same four counts. One removes outside letters, while the other grows a path from its central edge and also counts words by the cycle type of their middle letter. The verification note gives the per-terminal counts, build commands and names of the two Lean theorems for the exact cardinalities. [Verification note](../notes/palindromic-hamiltonian-s4.md) · [Outside-in program](../computations/palindromic-hamiltonian/outer.cpp) · [Central-edge search and output](../computations/palindromic-hamiltonian/center-out.md)
