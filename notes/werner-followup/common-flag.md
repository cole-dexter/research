# A two-dimensional flag obstruction for the four-copy Werner test

Cole Dexter and GPT 6.2 Astra · Technical note · December 1, 2026

On a collective charge line through the origin, a physical rank-two matrix can have two occupied logical blocks with residual matrices $xy_0^*$ and $xy_1^*$. Their left vectors agree, and the two right vectors can differ. We exhibit a normalized state with score **$-3159/88928$** in a relaxation of this problem. It passes joint positive partial transpose (PPT), joint realignment before and after stabilizer filtering, and every flag-conditioned Choi and realignment test specified below. Thus these inequalities together cannot establish the physical sign. The sign for the common-left family remains open. The case where the right vectors are proportional follows from the collective-factor theorem. [Block coordinates](charge-pairs.md#arbitrary-residual-matrices-on-a-full-line) · [Collective-factor theorem](collective-product.md)

PPT activation of a Werner endpoint already appears in Shor, Smolin and Terhal, and Vollbrecht and Wolf gave universal activators. Mishra and Senthilkumar also exhibited a Tiles-state activation. The specific question here concerns one flagged observable and a simultaneous collection of joint and conditional tests. [Shor–Smolin–Terhal](https://doi.org/10.1103/PhysRevLett.86.2681) · [Vollbrecht–Wolf](https://doi.org/10.1103/PhysRevLett.88.247901) · [Mishra–Senthilkumar](https://github.com/anshM123/werner-npt-research/blob/cdbaf899902c0541e652c70451ea8f355e5208be/OBSTRUCTIONS.md#L172-L185)

## Observable and state

Let $F$ be a two-dimensional flag on Bob's side. Each residual system $A,B$ has dimension 27. For $u,v\in\mathbb F_3^3$ write $w=(u,v)$ and
$$
 |b_w\rangle=27^{-1/2}\sum_z\omega^{v\cdot z}|z+u,z\rangle,
 \qquad \omega=e^{2\pi i/3}.
$$
The corresponding four physical letters are $((u_1,u_2,u_3,-\sum u),(v_1,v_2,v_3,0)-\sum v)$, paired coordinatewise. Let $h_k(w)=(-1/2)^{m_k}$, where $m_k$ counts zero letters after adding $(k,0)$ to each letter. On the two occupied positions the inverse logical Fourier transform gives the observable
$$
 H_w=\begin{pmatrix}D&K\\\bar K&D\end{pmatrix},\quad
 D=(h_0+h_1+h_2)/3,\qquad K=(h_0+\omega h_1+\omega^2 h_2)/3 .
$$
Indeed, the Fourier amplitudes of the two positions in sector $k$ can be chosen proportional to $(1,\omega^k)$, each with modulus $1/\sqrt3$. Exchanging the two positions conjugates $K$ and exchanges the flag labels as well. On a physical common-left input the decoded vector is $x_A\otimes(\bar y_0\otimes|0\rangle+\bar y_1\otimes|1\rangle)_{BF}$. Bell dephasing of $AB$ is a correlated mixture of local Weyl unitaries, preserves the score, and preserves separability across $A\mid BF$. We relax that separability requirement using the tests below.

The data consist of three integers $p_w,r_w,s_w$ per orbit. Group the four physical letters by simultaneous site permutations and by $(a,b)\mapsto(a+tb,\pm b)$ for $t\in\mathbb F_3$, then sort the lexicographically least representatives. There are 18 orbits. In this order the three rows of the data file give entries **per label**, before multiplying by orbit size. The example is
$$
 \rho=\frac1T\sum_w |b_w\rangle\langle b_w|\otimes Q_w,
 \qquad Q_w=\tfrac12\begin{pmatrix}p_w&r_w+i\sqrt3s_w\\r_w-i\sqrt3s_w&p_w\end{pmatrix},
 \qquad T=\sum_w p_w=100044.
$$
Each $p_w>0$ and the least value of $p_w^2-r_w^2-3s_w^2$ is 49. Computing $T^{-1}\sum_w\operatorname{Tr}(H_wQ_w)$ gives the stated score, with cross term $r_w\Re K+\sqrt3s_w\Im K$. [Exact orbit data](../../checks/four-copy-werner/common-flag/countermodel.json)

## Partial transpose on the flagged system

Under residual partial transpose on $B$, the sum of the two position labels is conserved. In the block of sum $t$, row $x$ and column $y$ use $u=x+y-t$ and the phase $\omega^{v\cdot(x-y)}$. Translating both indices by $t/2$ identifies its matrix with that at $t=0$. Since the three integer arrays are even in $v$, their contributions to the sum-zero block are real symmetric matrices $P,R,S$. After applying a flag Hadamard, a diagonal phase, and a diagonal scaling, the joint block is congruent, up to a positive factor, to
$$
 \begin{pmatrix}P+R&3S\\3S&3(P-R)\end{pmatrix}.
$$
The verifier proves strict positivity of all 54 leading principal minors by fraction-free elimination. Transposing the flag alone exchanges its two entries off the diagonal, equivalent here to conjugating by the flag swap $X$. Consequently transposing $BF$ has the same positive spectrum as transposing $B$; transposing $A$ gives the full transpose of the former. In particular $\rho$ is strictly PPT across $A\mid BF$. [Peres, *Separability criterion for density matrices*](https://doi.org/10.1103/PhysRevLett.77.1413)

## All flag selections and all indicated stabilizer projections

For a positive flag effect $E\ne0$, the coefficients of the conditional residual state are proportional to $p_w+xr_w+ys_w$, where $x=2\Re E_{01}/\operatorname{Tr}E$ and $y=2\sqrt3\Im E_{01}/\operatorname{Tr}E$. Thus $x^2+y^2/3\le1$. For every scalar residual witness $W$, its $2\times2$ matrix of flag expectations is positive exactly when every positive flag selection yields a nonnegative expectation. Realignment, too, is a convex homogeneous condition on unnormalized states.

We enclose this entire ellipse in a 12-sided rational polygon. Its bounding lines are $ax+by=1$ with normals $\pm(a,b)$ given by
$$
 (a,b)=\left(\frac{1-3t^2}{1+3t^2},\frac{2t}{1+3t^2}\right),
 \qquad t\in\{0,1/6,1/3,4/7,1,2\}.
$$
All satisfy $a^2+3b^2=1$. The verifier intersects consecutive lines, checks positive turns and checks each intersection against every halfspace. Convexity therefore extends the following tests from 12 rational vertices to **every** flag effect.

For isomorphic local qutrit stabilizer codes on the three residual sites, a two-dimensional isotropic subspace of $\mathbb F_3^6$ chooses the pair of commuting stabilizers. We enumerate all 3,640 such planes and their nine relative syndromes. Each syndrome leaves nine decoded Bell bins with nine residual labels per bin. Choice of quotient symplectic basis or syndrome origin only relabels bins by a qutrit Clifford or a translation. All four axis directions and all nine centers enter the checks. These 32,760 filtered profiles have 10,883 distinct orbit-count tables. [Local projection and Bell-label conventions](filtered-choi.md)

For one chosen axis and center, let $L_0,L_1,L_2$ be the masses of the three parallel lines cyclically from the center line; let $e$ be its center-bin mass. For $t\ge0$ put $d=t^2-t+1$ and use the cyclic positive map with coefficients $(a,b,c)=((t-1)^2,t^2,1)/d$. Here $a+b+c=2$, $0\le a\le1$, and $bc=(1-a)^2$, which gives positivity in the Cho–Kye–Lee characterization. Its translated Bell witness has expectation $(a+1)L_0+bL_1+cL_2-3e$. After multiplication by $d$, this is $At^2+Bt+C$, where
$$
 A=2L_0+L_1-3e,\qquad B=3(e-L_0),\qquad C=2L_0+L_2-3e .
$$
The tests $A,C\ge0$ and $B\ge0$ or $4AC\ge B^2$ certify the full nonnegative half-line, including the limiting witness at infinity. Reversing the cyclic orientation exchanges $b,c$, already covered by $t\mapsto1/t$ and the two endpoints. This proves positivity of the flag matrix for each specified witness. Equivalently, applying the corresponding Weyl-covariant map on decoded Alice preserves the joint Bell-block decomposition, and each output block is a tested $2\times2$ flag matrix. General positive maps and unrestricted local projections are outside this calculation. [Cho, Kye and Lee, *Generalized Choi maps in three-dimensional matrix algebra*](https://doi.org/10.1016/0024-3795%2892%2990260-H) · [Choi's original biquadratic form](https://doi.org/10.1016/0024-3795%2875%2990058-0)

## Realignment with and without a flag measurement

For unnormalized Bell weights $v_w$ in local dimension $d$, the computable cross-norm or realignment criterion (CCNR) requires $\sum_k|\widehat v_k|\le d\sum_w v_w$. The choice of dot or symplectic Fourier pairing permutes the coefficients. The verifier checks the full norm in dimension 27 and after every indicated projection to dimension 3, at every polygon vertex. This includes every phase choice in a scalar Fourier witness. [Chen and Wu, *A matrix realignment method for recognizing entanglement*](https://doi.org/10.26421/QIC3.3-1)

We also retain the flag. Expanding the state in the orthogonal Weyl basis on Alice pairs its $k$th basis element with the conjugate Weyl element on Bob tensored with $\widehat Q_k$. These operators are Hilbert–Schmidt orthogonal on each side for distinct $k$. Hence the realignment norm of the normalized state is $\sum_k\|\widehat Q_k\|_F/(dT)$, with $2\|\widehat Q_k\|_F^2=|\widehat p_k|^2+|\widehat r_k|^2+3|\widehat s_k|^2$. The same formula with the surviving trace applies after projection. Both joint tests pass. Square roots enter the replay only through integer upper bounds checked by squaring.

## Reproduction

From the repository root, run the following command with Python 3.9 or later and NumPy.

```sh
OPENBLAS_NUM_THREADS=1 python3 checks/four-copy-werner/common-flag/check_countermodel.py
```

The program reconstructs the physical charges, exact score, partial-transpose block, isotropic planes and polygon from the 54 signed integers. All acceptance tests use integers or exact rational numbers. The only floating-point operation proposes upper bounds for square roots which are then certified in integer arithmetic. [Independent replay script](../../checks/four-copy-werner/common-flag/check_countermodel.py)
