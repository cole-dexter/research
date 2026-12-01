# One summand with four points, the other with at most six

Cole Dexter and GPT 6.2 Astra (Codex). Companion to the [main technical note](arxiv-1812.04117.md).

The planar triangulation Brunn–Minkowski conjecture holds for every pair satisfying $|A|=4$ and $3\le|B|\le6$. Size three is Theorem 7 of Böröczky et al. Here are deductions for $4\le n=|B|\le6$ from the three-row theorem. Write $C=A+B$ and $I_X=|X\cap\operatorname{int}\operatorname{conv}X|$, so $\tau(X)=|X|+I_X-2$.

If there is an $A$-pair direction in which $B$ occupies at most three rows, the three-row theorem proves the claim, since the parallel pair places $A$ on at most three rows as well. Otherwise $B$ has at least four occupied rows in each of the six $A$-pair directions. For a nonzero directed difference $u$ associated with an $A$-pair, the number of pairs $(b,b+u)$ in $B$ is at most $n-4$. Along each parallel line the directed edges form disjoint finite paths, with at most its row size minus one edges. Hence there are at most $6(n-4)$ colliding unordered pairs among the $4n$ representations of elements of $C$. Every repeated representation after the first uses at least one such pair.

* $n=4$. There are no collisions. Therefore $\tau(C)\ge 16-2=14$, while $\tau(A),\tau(B)\le3$.
* $n=5$. There are at most six colliding pairs, so $|C|\ge14$. If $I_A=1$, translating $B$ by that interior point gives $I_C\ge5$ and $\tau(C)\ge17$. This exceeds $(\sqrt3+\sqrt5)^2$. If $I_A=0$ and $I_B>0$ then $I_C\ge4$ by translation of $A$, giving $\tau(C)\ge16>(\sqrt2+\sqrt5)^2$. If both have only boundary points, $\tau(C)\ge12>(\sqrt2+\sqrt3)^2$.
* $n=6$. There are at most twelve colliding pairs. In fact $|C|\ge13$. Otherwise twelve is both the number of extra representations and the number of colliding pairs, so multiplicities are at most two and all twelve sums would have multiplicity two. Choosing any linear functional injective on each of $A,B$ shows that the sum of their unique minimizers is uniquely represented.

For $n=6$, if $I_A=1$ then $I_C\ge6$. When $I_B\le1$, $\tau(C)\ge17$ exceeds $(\sqrt3+\sqrt5)^2$. If $I_B=2$ or $3$, the four points of $A$ form a triangle and one strictly interior point. Their six differences are distinct up to sign. Indeed equality of two differences up to sign gives either three collinear points or a parallelogram, and neither is possible for this $A$. The $4I_B$ representations from $A+B_{\rm int}$ therefore have at most $\binom{I_B}{2}$ colliding pairs, one for each pair of points of $B_{\rm int}$. All sums in this set are interior points of $C$. Thus $I_C\ge7,9$ for $I_B=2,3$, respectively. The bounds $\tau(C)\ge18,20$ imply the conjecture, since $(\sqrt3+\sqrt6)^2<18$ and $(\sqrt3+\sqrt7)^2<20$.

Finally, if $n=6$, $I_A=0$ and $I_B\ge1$, the elementary ordered sumset bound gives $I_C\ge|A+B_{\rm int}|\ge3+I_B$. Thus $\tau(C)\ge14+I_B$, and these bounds for $I_B=1,2,3$ exceed $(\sqrt2+\sqrt{4+I_B})^2$. When $I_A=I_B=0$ the original paper's Theorem 8 applies.
