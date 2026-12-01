# Strict four-copy positivity on equal-leverage parity planes

Cole Dexter and GPT 6.2 Astra · [Four-copy Werner investigation](../four-copy-werner.md)

Let $H_s=\{x\in\mathbb F_3^4:\sum_i x_i=s\}$ and $H=H_0$. A two-dimensional complex subspace $E\subset\mathbb C^H$ has **equal leverage** if the diagonal of its orthogonal projection is constantly $2/27$ in the physical word basis. For every such $E$, the four-copy qutrit Werner endpoint has a strictly positive compression to $E$ on Alice and the entire 81-dimensional space on Bob. For unit inputs the unscaled energy is at least $1/1728$ on the matched syndrome. On each of Bob's two nonmatching syndromes, the unscaled energy is at least $5/486$ for every unit input. Strict positivity on those two syndromes also holds for any fixed two-plane with all 27 coordinate functionals nonzero.

For a physical coefficient matrix $C$, vectorized by $|x\rangle\langle y|\mapsto |x\rangle\otimes|y\rangle$ in the computational basis, write $q_4(C)$ for the expectation of $(I-|\Omega\rangle\langle\Omega|/2)^{\otimes4}$, with $\Omega=\sum_{a=0}^2|aa\rangle$. Put $Q=16q_4$. Decompose the columns as $C=(C_0,C_1,C_2)$ according to the syndrome $H_s$. With all rows in $H$, the sector formula gives $Q(C)=\sum_s Q(C_s)$, and no term couples two syndromes. We use the previously derived matched-sector formula, its central spectral minimum $-4$, and the mismatched-syndrome charging of singleton cells to rectangles. [Parity-sector formulas and prior results](weight-four.md) · [Tomar, physical mismatch-sector calculation, §4.2](https://doi.org/10.5281/zenodo.23992370)

Choose an isometric column frame $U:\mathbb C^2\to E$. Write $a_x=U^*e_x$. With equal leverage the vectors satisfy $\|a_x\|^2=2/27$ and $\sum_x a_x a_x^*=I_2$. In particular every column $c=Uh$ of $C$ satisfies $|c_x|^2\le(2/27)\|c\|^2$. Equality for a nonzero column holds precisely when $h$ spans the line of $a_x$.

## The matched syndrome

Write $g_x=C_{xx}$, $M_j=\sum_{d(x,y)=j}|C_{xy}|^2$, and $S_{xy}=(-1)^{d(x,y)}$, with $d$ Hamming distance. The coherent distance-two contribution is nonnegative, and the positive singleton contributions are $8M_3+16M_4$. Therefore
$$
 Q(C_0)\ge g^*(S+4I)g + 8(M_3+M_4)-4\|g\|^2 .
$$
The first term is nonnegative by the matched central spectrum. For a column $c$ at $y$, the ball $A_y=\{x:d(x,y)\le2\}$ contains thirteen words: the center and twelve displacements changing an ordered pair of coordinates by $+1,-1$. Hence its complement carries at least $(1-13\cdot 2/27)\|c\|^2=\|c\|^2/27$. This pays $4|c_y|^2$ from its weight-eight far mass. If a nonzero column attains equality, all thirteen coordinates in its ball must attain the leverage cap.

For distinct centers separated by distances two, three and four, the respective ball intersection sizes are seven, six and four. These counts follow by translating one center to zero, taking the representative second center $1200$, $1110$ or $1122$, and enumerating the twelve ordered coordinate-pair displacements from zero together with zero itself. Simultaneous permutations and negation cover every center at each distance. Lean checks the ball size and the allowed intersections after translation to zero by kernel reduction, with no axioms. The matrix estimates below have written proofs. [Finite Lean check](../../proofs/four-copy-werner/ParityBall.lean) Thus two distinct balls always intersect and have a union of at least fourteen words. If two nonzero columns attained equality, their logical vectors would each span the line of $a_x$ at any shared word. A single unit logical vector would then realize $2/27$ simultaneously on at least fourteen coordinates, exceeding its unit mass. Consequently a putative nonzero matrix of zero energy would have exactly one nonzero column. Its diagonal entry at that column is nonzero by saturation. The central term $g^*(S+4I)g=5\|g\|^2$ is then strictly positive, a contradiction.

**A quantitative matched margin.** Set $a=2/27$ and write $v_x=a_x/\sqrt a$, so $\|v_x\|=1$ and $\sum_x v_xv_x^*=I/a$. For a logical unit column vector $r$ define
$$
 D(v,r)=\sqrt{1-|v^*r|^2},\qquad e_y(r)=\sum_{x\in A_y}D(v_x,r)^2.
$$
The distance $D$ is the Frobenius distance between the two rank-one orthogonal projections divided by $\sqrt2$ and thus satisfies the triangle inequality. The mass outside the ball of a normalized physical column $Ur$ is $1-13a+a e_y(r)$. Its contribution to $8(M_3+M_4)-4\|g\|^2$ is at least $8a e_y(r)$ times its squared column norm, since $8(1-13a)-4a=0$.

At most one center has $\min_r e_y(r)\le1/4$. Otherwise choose minimizing directions $r_y,r_z$ for two centers, and put $k=|A_y\cap A_z|$. Some word in the intersection has sum of squared distances to those directions at most $1/(2k)$. The triangle inequality then gives $D(r_y,r_z)^2\le1/k\le1/4$. On $A_z\setminus A_y$ use $D(v_x,r_y)^2\le2D(v_x,r_z)^2+2D(r_z,r_y)^2$. The total squared distance to $r_y$ over the union of the two balls is therefore at most
$$
 1/4+2(1/4)+2(13-k)/4\le21/4.
$$
The frame identity gives a lower bound $|A_y\cup A_z|-1/a\ge19-27/2=11/2$, a contradiction.

Normalize the matched matrix to have squared Frobenius norm one. Choose the exceptional center $y$ if it exists, and otherwise any center. Write $b$ for the sum of squared norms of all columns except $y$. If $b\ge1/16$, the positive central remainder $S+4I$ and the preceding column estimate give $Q(C_0)\ge8a b/4\ge1/108$. If $b<1/16$, drop the coherent distance-two contribution. The far singleton cost at $y$ alone is at least $(8/27)(1-b)$; its own central diagonal is also nonnegative. The sum of the central and far terms on the other columns is nonnegative by the preceding matched inequality, whose proof did not use the dropped coherent term. The central cross term has absolute value at most
$$
 2|g_y|\sum_{z\ne y}|g_z|
 \le 2a\sqrt{26}\sqrt{b(1-b)} <(24/27)/4=2/9 .
$$
Thus $Q(C_0)\ge(8/27)(15/16)-2/9=1/18$ in this case. In both cases $q_4(C_0)\ge\|C_0\|_F^2/1728$.

## The nonmatching syndromes

Fix $s=1$ or $2$. For each coordinate $i$ and letter $a$, put $R=\{x\in H:x_i=a\}$. Form the $9\times9$ matrix $M_{xu}=C_{x,u+s e_i}$, $x,u\in R$. The rows split into three lines, each obtained by shifting all three coordinates other than $i$ together. Write $D_j$ for the three diagonal line projectors and $t_j=\operatorname{Tr}(D_j M)$. The physical weight-one sector is exactly
$$
 2\bigl(|\textstyle\sum_j t_j|^2-2\sum_j|t_j|^2+2\sum_{x\in R}|M_{xx}|^2\bigr).
$$
Each off-diagonal cell of $M$ has physical distance three or four. Distribute its full singleton weight equally over the rectangles containing it. A weight-three displacement has two letters $s$ and one $-s$, so it gives $8/2=4$ to each incident rectangle. A weight-four displacement has one or four letters $s$, giving at least $16/4=4$ per rectangle. The remaining coherent distance-two sectors are nonnegative. It follows that
$$
 Q(C_s)\ge 2\sum_R\left(2\|M\|_F^2-2\sum_j|t_j|^2+|\textstyle\sum_j t_j|^2\right).
$$

Let $P$ be the orthogonal projection onto the image of the restricted row frame $U_R$. We have $M=PM$. Set $w_j=\operatorname{Tr}(D_jP)$. The matrices $PD_j$ are pairwise Hilbert–Schmidt orthogonal, with squared norms $w_j$ and inner products $\langle PD_j,M\rangle=t_j$. In particular $\sum_j|t_j|^2/w_j\le\|M\|_F^2$ whenever the weights are positive. With $v_j=\sqrt{w_j}$ define the three-by-three Hermitian matrix
$$
 K=2I-2\operatorname{diag}(w)+vv^*.
$$
The expression in parentheses is the quadratic form of $K$ on $(t_j/\sqrt{w_j})_j$, plus twice the squared norm of the Hilbert–Schmidt component of $M$ perpendicular to the three matrices $PD_j$.

If all 27 row functionals of $E$ are nonzero, every $w_j$ is positive and $\sum_j w_j=\operatorname{rank}(P)\le2$. The diagonal entries of $K$ are $2-w_j>0$, its two-by-two principal minors are $4-2(w_j+w_k)>0$, and
$$
 \det K=8-4\sum_jw_j+4w_1w_2w_3>0 .
$$
Thus every nonzero rectangle costs positive energy. If all rectangles vanish, a column can be supported only at distance two. A displacement with sum $s$ and weight two must have two discrepancies $-s$, giving just six choices of row per column. Two independent columns would span the whole range plane using at most twelve physical rows, contradicting the full coordinate support of $E$. A nonzero rank-one test already has positive energy: partial transpose turns each local operator on a product test into $I-F_{\rm swap}/2\succeq I/2$. This proves the qualitative nonmatching assertion.

For the uniform estimate, assume equal leverage. The positive matrix $U_RU_R^*$ is bounded above by $\|U_R\|_{\rm op}^2P$, and $\|U_R\|_{\rm op}^2\le\operatorname{Tr}(U_R^*U_R)=9\cdot2/27$. Therefore $P_{xx}\ge1/9$ throughout $R$ and $w_j\ge1/3$ for all three lines. At rank one $w_1=w_2=w_3=1/3$, giving $K\succeq(4/3)I$. At rank two, the minimum of $w_1w_2w_3$ under $w_j\ge1/3$ and $\sum w_j=2$ is $4/27$. Indeed fixing the sum of two free coordinates and moving one to its lower bound can only reduce their product in one of the two directions. Thus $\det K\ge16/27$. The sum of its positive eigenvalues is four, so the product of the two largest is at most four. It follows that $K\succeq (4/27)I$, and each expression in parentheses is at least $(4/27)\|M\|_F^2$.

Every cell of physical distance one, three or four occurs in at least one rectangle, since its displacement contains a letter $s$. The remaining six possible distance-two rows of each column carry at most $6\cdot2/27=4/9$ of its mass. Summing gives
$$
 Q(C_s)\ge2(4/27)(5/9)\|C_s\|_F^2=(40/243)\|C_s\|_F^2,
 \qquad q_4(C_s)\ge(5/486)\|C_s\|_F^2.
$$

## Uniformity in the full physical space

Put $m=1/1728$, the smaller of the matched and nonmatching unscaled margins. The syndrome decomposition yields $q_4(C)\ge m\|C\|_F^2$ whenever $\operatorname{ran}C\subset E$, with all of Bob's physical space allowed. Take any two-plane $E'$ in the full 81-dimensional physical Alice space satisfying $\|P_{E'}-P_E\|_{\rm op}\le\varepsilon\le m/3$. For a unit matrix $C'$ of range in $E'$, its orthogonal projection $C=P_E C'$ has $\|C-C'\|_F\le\varepsilon$ and $\|C\|_F^2\ge1-\varepsilon^2$. The physical four-copy operator has norm one, giving $|q_4(C')-q_4(C)|\le2\varepsilon$. Hence
$$
 q_4(C')\ge m(1-\varepsilon^2)-2\varepsilon>0 .
$$
This radius applies to perturbations that leave the parity code. The unrestricted four-copy problem remains open.
