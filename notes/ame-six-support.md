# A lower bound on the support of four maximally entangled six-level systems

Cole Dexter and GPT 6.2 Astra · Technical note · December 1, 2026

**Every absolutely maximally entangled pure state of four six-level systems has at least 44 nonzero coefficients in every orthonormal product basis.** Pandya gave explicit 60-term states and asked whether the gap between the lower bound of 38 and the upper bound of 60 could be closed. The bound proved here leaves the exact minimum in **[44, 60]**. It applies to complex amplitudes, including after arbitrary changes of local basis. The quantity counted is the number of nonzero coefficients in a single product basis. [Pandya, §VI, p. 8 (November 16, 2026)](https://arxiv.org/pdf/2610.16673v2)

The existence of an AME(4,6) state was established in 2022 by Rather and coauthors in their quantum version of Euler’s 36 officers problem. Pandya credits parallel constructions of 60-term states to Bruzda and Rather. The lower-bound argument below starts with Pandya’s observation that a coefficient of modulus $1/6$ exhausts every pair row that contains it. [Rather et al., Phys. Rev. Lett. 128, 080507 (2022)](https://doi.org/10.1103/PhysRevLett.128.080507) · [Pandya, §§II and VI](https://arxiv.org/abs/2610.16673)

## Pair projections

Write $T_x=6\psi_x$ for $x\in\{0,\ldots,5\}^4$. Absolute maximal entanglement means each of the three ways to reshape $T$ into a $36\times36$ matrix, grouping two parties against the other two, gives a unitary matrix. Thus the squared moduli on the tuples with any prescribed pair of coordinates sum to one.

Call a tuple *saturated* if $|T_x|=1$. Let $t$ be the number of such tuples and put $m=36-t$. For each pair of parties, the $t$ saturated tuples occupy $t$ distinct pair cells. Call the other $m$ cells *residual*. Every residual cell must occur in at least two nonzero tuples, since a single one would have modulus one. A nonsaturated nonzero tuple projects to a residual cell in all six pairs. Counting in any one pair projection, the support is therefore at least $t+2m=36+m$. It suffices to prove $m\ge8$.

For a symbol $a$ at party $i$, write $d_i(a)$ for its number of residual partners at party $j$. This equals six minus the number of saturated tuples with $x_i=a$, independent of $j$. Call $a$ active if $d_i(a)>0$, and let $r_i$ be the number of active symbols at party $i$. If $d_i(a)=1$, each of the other three symbols of a nonsaturated nonzero tuple containing $a$ would be forced. The residual cell involving $a$ would have at most one nonzero tuple, a contradiction. Thus positive degrees are at least two.

If $m>0$, each residual pair is a simple bipartite graph on the active symbols, with $m$ edges, minimum degree at least two, and both vertex parts nonempty. In particular, $2\le r_i\le\lfloor m/2\rfloor$ and $r_i r_j\ge m$ for all distinct $i,j$.

One additional inequality counts incidences with saturated tuples. If a saturated tuple $x$ has $\ell(x)$ active symbols, then

$$
\sum_x \ell(x)=6\sum_i r_i-4m,\qquad
\sum_x\binom{\ell(x)}2=\sum_{i<j}r_i r_j-6m.
$$

Here each sum on the left ranges over the $36-m$ saturated tuples. At a single party there are $6r_i-m$ occurrences of active symbols among those tuples. At a pair of parties there are $r_i r_j-m$ occurrences with both symbols active. Summing $\binom{\ell}2\ge\ell-1$ gives

$$
\sum_{i<j}r_i r_j-6m\ \ge\ 6\sum_i r_i-4m-(36-m). \tag{1}
$$


## Excluding the small values of $m$

- If $m=0$, the 36 saturated tuples give a bijection onto the 36 cells in each pair of coordinates. Reading the last two coordinates as functions of the first two gives two orthogonal Latin squares of order six. Tarry proved that none exist. [Stinson’s short proof, J. Combin. Theory A 36 (1984), 373–376](https://doi.org/10.1016/0097-3165(84)90044-X)
- For $1\le m\le3$ the bounds on $r_i$ are inconsistent. For $m=5$, all $r_i$ must equal two, yet $r_i r_j=4<5$.
- For $m=4$, all four parties have two active symbols and each residual pair graph is the complete $2\times2$ board. In each flattening, the four residual rows can have nonzero entries only in the four residual columns, since the other columns have a saturated entry. Restricting to the active symbols therefore gives a four-qubit tensor whose three $4\times4$ flattenings are unitary. Dividing this tensor by two gives an AME(4,2) state, contrary to the four-qubit impossibility theorem. [Higuchi and Sudbery, Phys. Lett. A 273 (2000), 213–217](https://doi.org/10.1016/S0375-9601(00)00480-1)
- For $m=7$, every $r_i$ equals three since $2\times3<7$. Equation (1) would give $12\ge15$.
- For $m=6$, each $r_i$ equals two or three. At most one can equal two. Sizes $(2,3,3,3)$ would give $9\ge12$ in (1). It remains to exclude four ternary alphabets.

## The four ternary alphabets

Each residual pair graph now has six edges and all six vertices have degree two. Its three missing cells form a perfect matching. Denote the corresponding permutation from party $i$ to party $j$ by $p_{ij}$, with $p_{ji}=p_{ij}^{-1}$.

Fix a residual cell $(a,b)$ at parties $i,j$. For each other party $k$, a completing symbol must avoid both $p_{ik}(a)$ and $p_{jk}(b)$. If these forbidden symbols differ, only one choice at $k$ remains. Since the cell needs at least two completing tuples, the two forbidden symbols must coincide at one or both of the two remaining parties. For a fixed $k$ coincidence holds on the three-cell matching $b=p_{jk}^{-1}p_{ik}(a)$. The two such matchings must cover all six residual cells. Hence they are disjoint, and each avoids the three forbidden cells.

Label each alphabet by $\mathbb F_3$, relabeling parties $1,2,3$ so that $p_{01},p_{02},p_{03}$ become identities. For an edge $ij$ away from party 0, the coincidence matching via 0 is now the identity and is disjoint from $p_{ij}$. Thus each $p_{ij}$ away from 0 is fixed-point-free. Both fixed-point-free permutations of $\mathbb F_3$ are translations, so write every $p_{ij}(a)=a+s_{ij}$, with $s_{ji}=-s_{ij}$.

Set $h_{ijk}=s_{ij}+s_{jk}-s_{ik}$. These triangle sums alternate in their indices. Relative to the forbidden translation $s_{ij}$, the coincidence matching via $k$ has shift $-h_{ijk}$. For a fixed oriented edge $ij$, the shifts via the two other vertices are distinct and nonzero. The corresponding triangle sums are consequently negatives of each other. Writing $c=h_{012}\ne0$, the edges $01$, $02$ and $12$ respectively force

$$
h_{013}=-c,\qquad h_{023}=c,\qquad h_{123}=-c.
$$

But $h_{123}-h_{023}+h_{013}-h_{012}=0$, since each edge term cancels. Substitution gives $-4c=0$ in $\mathbb F_3$, impossible. This rules out $m=6$ and completes the proof.

## Verification and the remaining interval

The finite steps also admit a direct check with Python’s standard library. Run `python3 checks/ame-six-support.py` from the repository root. The script checks (1) and the size restrictions for $1\le m\le7$. Independently of the triangle-sum proof, it tries all $6^3=216$ choices of the three unfixed ternary matchings, testing all $3^4=81$ tuples in each case. In 201 cases some residual cell has zero possible tuples, and in the other 15 some residual cell has only one. The code checks these finite claims in integer arithmetic. The translation from quantum states to the pair-cell constraints and the four-qubit theorem are used in the written proof. [Verification script](../checks/ame-six-support.py)

The first remaining possibility is $m=8$. The degree, capacity and incidence bounds leave four sorted active-alphabet sizes, namely $(2,4,4,4)$, $(3,3,4,4)$, $(3,4,4,4)$ and $(4,4,4,4)$. A finite next test is to generate pair graphs of these sizes with the same degree at each symbol across the three incident graphs, then reject any residual cell admitting fewer than two four-tuples. Realizing a surviving pattern would also require complex amplitudes satisfying all three unitarity conditions and a compatible set of saturated tuples on the six-symbol alphabets.
