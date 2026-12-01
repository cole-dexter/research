# Two nearly saturated cuts locate a four-qutrit product core

Cole Dexter and GPT 6.2 Astra · Supporting note to the [four-copy Werner investigation](../four-copy-werner.md)

Let $C$ be a matrix on four qutrits with rank at most two and Hilbert–Schmidt norm one. A *product core* is a normalized rank-two projector on one site tensored with three rank-one projectors, up to an overall phase. This note gives an explicit distance to such a core from the one-block and two-block Werner quadratic forms. The estimates use the ordinary Hilbert–Schmidt metric on matrices.

Yan's Theorem 6.5 (10 November 2026) classifies exact interior equality under nonnegativity of all grouped endpoints and bounds the distance from a nearly extremal matrix to a multiple of its range projector. His Lemma 6.4 identifies the product structure of a projector that saturates a bipartite cut. Here two nearly saturated cuts give an explicit distance from the range projector itself to a product core. This estimate uses their measured deficits and applies before the sign of the four-copy endpoint on $C$ is known. [Yan, Lemma 6.4 and Theorem 6.5](https://zenodo.org/records/24114803/files/Yan_Grouped_endpoint_forms_Werner_preprint.pdf#page=17)

For a complementary two-by-two partition $S|T$, write

$$
Q_{S|T}(X)=\|X\|_F^2-
\tfrac12\big(\|\operatorname{Tr}_S X\|_F^2+\|\operatorname{Tr}_T X\|_F^2\big)
+\tfrac14|\operatorname{Tr}X|^2,
\qquad
\bar Q(X)=\tfrac13\sum_{S|T}Q_{S|T}(X).
$$

Choose a rank-two projector $\Pi$ containing the range of $C$ and put $P=\Pi/\sqrt2$, $\rho=\Pi/2$, and $d=1-|\operatorname{Tr} C|^2/2$. Choose a phase so that $\operatorname{Tr}C\ge0$. If $\bar Q(P)\le\varepsilon\le10^{-4}$, there is a product core $T$ for which

$$
\|P-T\|_F^2\le 6s+8s^2<6.003\varepsilon\quad (\varepsilon>0),
\qquad s=\frac{2\varepsilon}{1+\sqrt{1-12\varepsilon}}.
$$

For $\varepsilon=0$ the same core has $P=T$. If $x=\|C-P\|_F$ and $y=\|P-T\|_F$, then

$$
x^2=2(1-\sqrt{1-d}),\qquad
\|C-T\|_F^2\le x^2+y^2+\sqrt2\,xy.
$$

At $t=487/1000$, the inputs $d<6.98\times10^{-5}$ and $\bar Q(P)<8.74\times10^{-5}$ give $\|C-T\|_F<0.0295$, inside the verified radius $0.031$. Independently, the inputs $d\le9.13\times10^{-6}$ and $\bar Q(P)\le1.145\times10^{-5}$ from the four-copy calculation at $t=47/100$ give $\|C-T\|_F<0.01065$. This estimate places $C$ inside any verified local radius of $0.014$ about the product-core orbit.

## A nearly saturated cut has a nearly pure side

For $\rho=\Pi/2$, write $\delta=Q_{S|T}(P)=3/2-\operatorname{Tr}\rho_S^2-\operatorname{Tr}\rho_T^2$. To see that $\delta\ge0$, let $F_S,F_T$ swap the two copies of the indicated systems. Then $\delta=\operatorname{Tr}[(\rho\otimes\rho)(I-F_S)(I-F_T)]$ because $\operatorname{Tr}\rho^2=1/2$. The two positive factors commute. Each of the three cut deficits therefore satisfies $\delta\le3\varepsilon$.

After interchanging $S,T$ if necessary, put $\alpha=1-\lambda_{\max}(\rho_S)\le\beta=1-\lambda_{\max}(\rho_T)$. The product of the two leading eigenvector projectors has probability at most $\|\rho\|_{\mathrm{op}}=1/2$. The union bound on their complements gives $\alpha+\beta\ge1/2$. The purity of each marginal is at most its largest eigenvalue. It is also at most $f(x)=(1-x)^2+x^2$ when the largest eigenvalue is $1-x$, by summing the squares of the residual eigenvalues.

If $\beta\ge1/2$, then $\operatorname{Tr}\rho_T^2\le1/2$. Thus $1-\delta\le\operatorname{Tr}\rho_S^2\le\min(1-\alpha,f(\alpha))$. This gives both $\alpha\le\delta<1/4$ and $2\alpha-4\alpha^2\le\delta$. If $\beta\le1/2$ and $\alpha\ge1/4$, both purities are at most $f(1/4)=5/8$ since $f$ decreases on $[0,1/2]$. That would force $\delta\ge1/4$. Hence $\alpha<1/4$ in this case as well. Now $\beta\ge1/2-\alpha$ implies that the sum of the two purities is at most $f(\alpha)+f(1/2-\alpha)=3/2-2\alpha+4\alpha^2$. In either case, solving the quadratic on $[0,1/4)$ gives

$$
\alpha\le\frac{\delta}{1+\sqrt{1-4\delta}}.
$$

## Two nearly pure sides select three spectator vectors

Take the two cuts of smallest deficits $\delta_1,\delta_2$, so $\delta_1+\delta_2\le2\varepsilon$. The selected sides of different two-by-two partitions meet in exactly one site. Call them $AB$ and $BC$. Let $u\in A\otimes B$ and $v\in B\otimes C$ be leading marginal eigenvectors with eigenvalues $1-\eta_1$ and $1-\eta_2$, respectively. Here letters naming sites are independent of the matrix $C$ used above. The bound for a single cut gives $s'=\eta_1+\eta_2\le s$.

Write $U=|u\rangle\langle u|_{AB}\otimes I_C$ and $V=I_A\otimes |v\rangle\langle v|_{BC}$, with identity factors on the fourth site and on any purifying system. For any purification of $\rho$, the normalized projections onto $U$ and $V$ have inner product of modulus at least

$$
\sqrt{1-\eta_1}\sqrt{1-\eta_2}-\sqrt{\eta_1\eta_2}
=\cos(\theta_1+\theta_2),\qquad \theta_i=\arcsin\sqrt{\eta_i}.
$$

Indeed, their components along the purification have lengths $\sqrt{1-\eta_i}$ and their orthogonal components have lengths $\sqrt{\eta_i}$. The right side is nonnegative because $s'<1$. It is a lower bound on $\|UV\|_{\mathrm{op}}$.

For the upper bound, the isometries $J_u:c\mapsto u\otimes c$ and $J_v:a\mapsto a\otimes v$ have range projections $U,V$ on the three sites. Thus $\|UV\|_{\mathrm{op}}=\|J_u^*J_v\|_{\mathrm{op}}$. In fixed bases write $M_{ab}=u_{ab}$ and $N_{bc}=v_{bc}$. The matrix of $J_u^*J_v$ has entry $\sum_b\overline{M_{ab}}N_{bc}$ in row $c$, column $a$. This is the transpose of $\overline{M}N$, and its operator norm is at most $\|M\|_{\mathrm{op}}\|N\|_{\mathrm{op}}$. The omitted identity factors preserve the norm. If $1-x_1,1-x_2$ are the two largest Schmidt probabilities, one from $u$ and one from $v$, the two estimates imply

$$
(1-x_1)(1-x_2)\ge\cos^2(\theta_1+\theta_2)
\ge1-(\sqrt{\eta_1}+\sqrt{\eta_2})^2\ge1-2s'.
$$

Consequently $x_1,x_2\le2s'$ and $x_1+x_2\le2s'+4(s')^2$.

Choose a matched pair $a,b$ of leading Schmidt vectors of $u$ and the leading local Schmidt vector $c$ of $v$ on the third site. The probability of the joint projector onto $a\otimes b$ is at least $(1-\eta_1)(1-x_1)$ since $\rho_{AB}\succeq(1-\eta_1)|u\rangle\langle u|$. The probability of $c$ is at least $(1-\eta_2)(1-x_2)$ by the corresponding marginal inequality for $v$. The two tests commute, so their product $Q$, which fixes three spectator vectors, has leakage

$$
\ell=1-\operatorname{Tr}(\rho Q)\le s'+x_1+x_2\le3s+4s^2.
$$

Inside the three-dimensional range of $Q$, take the subspace $Q(\operatorname{ran}\Pi)$. Its dimension is at most two. Extend it there to a two-dimensional subspace if its dimension is smaller. Let $\Pi'$ project onto the resulting subspace. For every $w\in\operatorname{ran}\Pi$, $\Pi'w=\Pi'Qw=Qw$. Therefore $\operatorname{Tr}(\rho\Pi')=\operatorname{Tr}(\rho Q)=1-\ell$. The range of $Q$ consists of the three fixed spectators tensored with an arbitrary vector on the fourth site. Every two-dimensional subspace inside it has the required product-core form. With $T=\Pi'/\sqrt2$ we have $y^2=\|P-T\|_F^2=2\ell$.

The constant in the statement follows from $0.999399^2<1-12\times10^{-4}$ and $2/1.999399<1.000301$. Thus $s/\varepsilon<1.000301$, and $6(1.000301)+8(10^{-4})(1.000301)^2<6.003$.

## Returning to a general rank-two matrix

The phase convention and $\Pi C=C$ give $\langle P,C\rangle_F=\sqrt{1-d}$ and the stated formula for $x^2$. Moreover $\Pi(C-P)=C-P$, while

$$
\|\Pi(P-T)\|_F^2
=\tfrac12\operatorname{Tr}[(I-\Pi')\Pi(I-\Pi')]
=\ell=\tfrac12y^2.
$$

Cauchy–Schwarz applied to $\langle C-P,\Pi(P-T)\rangle_F$ proves the combined distance bound. For $d\le10^{-4}$ we have $x^2=2d/(1+\sqrt{1-d})\le 2d/(2-d)\le1.0001d$. Together with $y^2\le6.003\varepsilon$ this gives the following rational checks. In the last column we substitute the tabulated upper bounds for $x,y$ and use $\sqrt2<1.415$. It is an upper bound for the **squared** distance.

| $t$ | $d$ at most | $\varepsilon$ at most | $x$ at most | $y$ at most | $x^2+y^2+1.415xy$ at most |
|---|---|---|---|---|---|
| $47/100$ | $0.00000913$ | $0.00001145$ | $0.003022$ | $0.008291$ | $0.00011332655883<0.01065^2$ |
| $487/1000$ | $0.0000698$ | $0.0000874$ | $0.008356$ | $0.02292$ | $0.0008661492568<0.0295^2$ |

Every entry follows by multiplying terminating decimals.

To obtain $\bar Q(P)$ from the original matrix, restrict all quadratic forms to matrices whose columns lie in $\operatorname{ran}\Pi$. Every such matrix has rank at most two. The two-copy Werner endpoint, applied to the two grouped sites, makes every $Q_{S|T}$ positive semidefinite on that linear space. Consequently $\sqrt{\bar Q}$ is a seminorm there. For $X=C-P$, discarding the two negative partial-trace terms yields

$$
\bar Q(X)\le 2(1-\sqrt{1-d})+\tfrac12(1-\sqrt{1-d})^2,
\qquad
\sqrt{\bar Q(P)}\le\sqrt{\bar Q(C)}+\sqrt{\bar Q(X)}.
$$

These estimates isolate the geometric argument from the separate numerical certificate and the local lower bound for the four-copy energy. [Two-copy and grouped endpoints](https://doi.org/10.5281/zenodo.23992387)

## Refinement from all three cuts

The preceding estimate also identifies the active site for the third cut. This gives the sharper bound $y^2\le1.518\varepsilon$ for some product core when $\varepsilon\le10^{-4}$. The leading constant as $\varepsilon\to0$ is $3/2$ and is optimal. The two numerical rows above use only the preceding, simpler estimate.

Let $T_0$ be the product core constructed above. The density matrices $P/\sqrt2$ and $T_0/\sqrt2$ have difference of rank at most four. Their trace distance is therefore at most $\|P-T_0\|_F/\sqrt2<0.018$. For any two-site marginal containing the active site of $T_0$, every rank-one outcome under $T_0/\sqrt2$ has probability at most $1/2$. Under $\rho$ its probability is less than $0.518$. By the one-cut bound, each near-pure side instead has largest eigenvalue at least $1-3\varepsilon>0.999$. Thus the three near-pure sides are precisely the three pairs of spectator sites.

Denote the spectators by $A,B,C$ and purify $\rho$, grouping the purifying system with the active site as a fourth factor $D$. For $i=1,2,3$ the three pair partitions of $ABCD$ now have largest Schmidt probabilities $1-\eta_i$, with
$$
z=\sum_i\eta_i\le\frac{3\varepsilon}{1+\sqrt{1-12\varepsilon}}.
$$
Choose a fully product unit vector whose squared overlap with the purification is maximal, and write this squared overlap as $1-L$. We already know $L\le L_0=3s+4s^2$, since fixing the three coarse spectator vectors and optimizing the unit vector on $D$ attains the spectator probability. In product bases starting with the maximizing vectors, the all-zero amplitude has modulus $\sqrt{1-L}$. All amplitudes with exactly one nonzero coordinate vanish. Indeed, holding three factors fixed and maximizing over the other forces its contraction to be parallel to the chosen basis vector.

For cut $i$, flatten the amplitude tensor into a matrix ordered with its zero row and column first. Write the resulting four blocks as a scalar $a$, a row $v$, a column $u$, and a matrix $E$. Set $h_i=\|E\|_F^2$. Its entries correspond to strings with at least one nonzero coordinate on each side of cut $i$. Every pair of distinct factors is separated in exactly two of the three cuts, so $\sum_i h_i\ge2L$. The matrix $aE-uv$ consists of minors of order two. The sum of their squared moduli is at most the sum over all minors of order two, which by singular-value decomposition is $\sum_{j<k}p_jp_k\le\eta_i$ for Schmidt probabilities with maximum $1-\eta_i$. Also $\|u\|\|v\|\le L/2$. Consequently
$$
\sqrt{1-L}\sqrt{h_i}\le\sqrt{\eta_i}+L/2,
\qquad L(2-\sqrt{3z}-11L/4)\le z.
$$
The second inequality follows by squaring the first and summing, using $\sum_i\sqrt{\eta_i}\le\sqrt{3z}$. The optimizing three spectators have leakage exactly $L$ after optimizing over $D$. Projecting the original plane onto these spectators as above therefore produces a product core with
$$
y^2\le\frac{2z}{2-\sqrt{3z}-11L_0/4}.
$$
For the stated range, $z\le1.500452\varepsilon$, $\sqrt{3z}<0.02122$, and $L_0<0.000301$. These give $y^2<1.518\varepsilon$ when $\varepsilon>0$.

For sharpness, let the original plane be spanned by $|0\rangle|a\rangle|00\rangle$ and $|1\rangle|b\rangle|00\rangle$, with $|\langle a,b\rangle|=c\to1$. Two of the cuts separate the first two sites, each with deficit $(1-c^2)/2$, and the third has deficit zero. A core active on the first site can capture probability $(1+c)/2$, the largest eigenvalue of the second marginal. This probability is optimal since that site is a spectator. Any core active elsewhere has a fixed spectator on the first site and captures probability at most $1/2$. Hence the minimum $y^2$ is $1-c$, while $\varepsilon=(1-c^2)/3$. Their ratio tends to $3/2$.
