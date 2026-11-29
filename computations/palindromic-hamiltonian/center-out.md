# Independent central-edge enumeration

Cole Dexter and GPT 6.2 Astra.

The program counts palindromic words of length 23 on the labelled elements of
the symmetric group on four points. Starting at the identity, their
successive right partial products visit all 24 elements exactly once.
Permutation products apply the left factor first, as in Kagey's worked example.
[Original question](https://math.stackexchange.com/questions/3717562/)

## Reproduction

A C++20 compiler and the standard library suffice. Run from this directory.

```sh
c++ -O3 -std=c++20 -Wall -Wextra -pedantic center_out.cpp -o center_out
./center_out 2
./center_out 3
./center_out 4
```

The respective totals are **1**, **12** and **764,135,616**. Each row prints a
per-middle-letter count by endpoint cycle type, its sum, and the number of
surviving prefixes at each search depth. The digits of a type are its cycle
lengths in ascending order, including fixed points. For example, 112 is a
transposition in the group on four points. The complete output of the last
command is in [census.txt](census.txt).

## Enumeration

Fix the middle letter $h$ and left-translate the middle edge so its vertices
are $1,h$. Suppose the current interval, read in its original direction, has
left endpoint $a$ and right endpoint $b$. For every unused choice $x$ of new
left endpoint the common letter added at both ends must be $g=x^{-1}a$.
The new right endpoint must therefore be $z=bx^{-1}a$. Extend the search if
$x$ and $z$ are distinct and both unused. The unused-vertex mask then loses
those two bits. After eleven extensions all 24 vertices have been used.
Left-translate by the inverse of the final left endpoint to restore the
initial partial product to 1. If the boundary vertices just before that
translation are $a,b$, the resulting final partial product is $a^{-1}b$.

Conversely, a valid rooted word has a unique translation carrying the
vertex immediately before its middle edge to 1. Reading its remaining
matched letters outward gives exactly one search branch. Conjugation maps
the count with a specified middle letter to the count with any conjugate
middle letter. The program therefore computes one row per nonidentity
conjugacy class and weights it by its size. At most 23 choices are possible
at each step, including the middle letter. The bound $23^{12}<2^{64}$ covers
the total and all per-depth and per-endpoint counts.

| Fixed middle letter | Size of its class | End transposition | End double transposition | End 3-cycle | End 4-cycle | Row sum |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Transposition | 6 | 25,492,960 | 0 | 0 | 19,096,400 | 44,589,360 |
| Double transposition | 3 | 0 | 14,215,808 | 17,253,568 | 0 | 31,469,376 |
| 3-cycle | 8 | 0 | 6,470,088 | 12,103,980 | 0 | 18,574,068 |
| 4-cycle | 6 | 19,096,400 | 0 | 0 | 23,170,064 | 42,266,464 |

Two checks probe the bivariate table. The sign of a palindrome is the sign
of its middle letter. Also, append the inverse of the total product to
close the Hamiltonian path. In the resulting cyclic word, the closing and
middle letters occupy the two positions fixed by reflection. Cutting at
the opposite position exchanges these two letters, giving another rooted
palindrome after translation. Cycle types in the symmetric group are
invariant under inversion, so multiplying each row by its class size
produces a symmetric matrix.

Every group automorphism that fixes such a word fixes each letter and
therefore every partial product. The Hamiltonian condition makes this
action free. The symmetric group on four points has 24 automorphisms, so
there are **31,838,984** orbits. Ordinary word reversal already fixes every
palindrome.
