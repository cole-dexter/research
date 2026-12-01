# Alice subspaces beyond the Fourier basis in the four-qutrit parity check

Cole Dexter and GPT 6.2 Astra · Supporting note to the [four-copy Werner investigation](../four-copy-werner.md)

Let $H$ be the 27 ternary four-letter words of coordinate sum zero. On matched inputs $C\in\mathbb C^{H\times H}$ write $Q=16q_4$, $g_x=C_{xx}$ and $M_k=\sum_{d(x,y)=k}|C_{xy}|^2$. With $S_{xy}=(-1)^{d(x,y)}$, the physical sector formula is
$$
Q(C)=g^*Sg+4F(C)+8M_3+16M_4.
$$
Here $F$ sums squared absolute sums over triples of distance-two entries with the same ordered mismatches. The spectrum of $S$ in decreasing order is $11,8,2,-4$ with multiplicities $1,6,8,12$. [Physical formula and spectrum](weight-four.md) · [Fourier subspaces](fourier-frames.md)

## A sufficient condition using weighted sums within a column

Partition $H$ into groups $L$. Choose a vector $v_L$ with nonzero coordinates on each group and let $U$ consist of the column vectors satisfying $\sum_{x\in L}\overline{v_x}u_x=0$ on every group. Within each group suppose the words have pairwise distances three or four. Write $w_{xy}=2$ for distance three and $4$ for distance four. Assume that for every $y\in L$,
$$
\sum_{x\in L\setminus\{y\}}\frac{|v_x|^2}{w_{xy}}\ \le\ |v_y|^2.
$$
Then $Q(C)\ge0$ for every complex matrix with range in $U$. If its rank is at most two, Bob may use all four qutrits. Indeed the column constraint and weighted Cauchy–Schwarz give
$$
|C_{yy}|^2\ \le\ \sum_{x\in L\setminus\{y\}}w_{xy}|C_{xy}|^2.
$$
Sum in $y$ and use $S\succeq-4I$. For arbitrary Bob, the two other column syndromes have nonnegative energy at rank at most two by the earlier theorem. [Nonmatching syndromes](weight-four.md#exact-positivity-in-both-mismatched-syndromes)

For instance partition $H$ into the nine lines parallel to $(1,1,2,2)$. Each line has all pairwise distances four. Each of the nine normals can be any unit vector whose three coordinates have squared magnitudes at least $1/5$, with arbitrary phases. This gives an 18-dimensional Alice space. There is no requirement that the magnitudes repeat from line to line. On distance-three triples the same test permits equal squared magnitudes. The argument also permits different line directions in the same partition whenever its distance and weight assumptions hold.

## What a generic 19-dimensional space does to the exact matched operator

Write $\mathcal K$ for the kernel of the physical matched operator. Its vectors have entries only at distance two and sum to zero in each coherent triple. There are 108 disjoint triples and $\dim\mathcal K=216$. The 12-dimensional negative eigenspace consists of diagonal matrices $\operatorname{diag}(g)$ with $Sg=-4g$.

**Proposition.** For a nonempty Zariski-open dense set of 19-dimensional Alice subspaces $U\subset\mathbb C^H$, the physical compression to $U\otimes\mathbb C^H$ has all 12 of the original negative eigenvalue directions, counted by inertia. The same is true generically in every dimension from 20 through 27. The negative tests furnished by the proof have unrestricted matrix rank. The earlier kernel-support obstruction rules out rank-two tests supported in the sum of the negative eigenspace and the kernel. [Rank restriction](weight-four.md#the-outstanding-equal-syndrome-sector)

**Proof.** Put $U=\ker G$, with $G$ an $8\times27$ matrix, and define
$$
T_G:\mathcal K\longrightarrow\mathbb C^{8\times27},\qquad Z\longmapsto GZ .
$$
In the difference basis on each triple, its determinant is a polynomial in the entries of $G$. The exact certificate below exhibits an integral $G$ for which this determinant is $74$ modulo $101$. Surjectivity thus holds on a nonempty Zariski-open set. In particular $G$ has linearly independent rows. The property is unchanged under invertible row operations, so defines an open dense set on the Grassmannian. For each negative diagonal $X$, solve $GZ=-GX$ with $Z\in\mathcal K$. Then $C=X+Z$ has all columns in $U$ and $Q(C)=Q(X)=-4\|X\|_F^2$. This map lifts the entire negative eigenspace linearly and injectively, giving an exactly 12-dimensional negative-definite subspace. Compression cannot increase negative inertia. For larger $U$, remove equations from one full-rank example. Surjectivity of the resulting rectangular map is again the nonvanishing of a maximal minor. The zero-equation case gives the original form.

For any exceptional positive-semidefinite compression of dimension at least 19, let $G$ impose the corresponding independent column equations. Then $X\mapsto GX+\operatorname{im}T_G$ on the 12-dimensional negative eigenspace must be injective. Otherwise some nonzero $X$ admits the negative lift above. In particular $\operatorname{codim}(\operatorname{im} T_G)\ge12$. At dimension 19 this requires $\operatorname{rank}T_G\le204$. The distinction between generic and every subspace is essential in the use of the determinant argument.

An upper bound valid for **every** Alice subspace follows by projecting one normalized negative maximally entangled eigenvector $\phi$. For $P$ the orthogonal projection on $U$ and $c=(P\otimes I)\phi$, write $a=\|c\|^2=\langle\phi,c\rangle=\dim U/27$. Its component perpendicular to $\phi$ has squared norm $a-a^2$. The full matched operator in the scale $Q$ is bounded above by $16I$, since its largest sector eigenvalues are $11$, $12$, $8$ and $16$. Thus $Q(c)\le-4a^2+16(a-a^2)<0$ whenever $\dim U\ge22$. This test has rank $\dim U$.

The generic transition is exact for this lifting argument. For an 18-dimensional Alice subspace take a nine-row $G$. The linear map $C\mapsto GC$ from the direct sum of the kernel and **all** coordinate diagonals is now square of size 243. The same explicit choice of coefficients gives determinant $82$ modulo $101$. Thus a generic 18-dimensional space admits no nonzero lift at all in this particular sum. The finite thresholds concern a single parity block at four copies. Lu previously studied asymptotic thresholds for random Alice subspaces of the full physical space as the number of copies tends to infinity. [Lu’s random-subspace result](https://github.com/LionSR/NPTEnt/blob/e1b34c52afcc15eb095a03673eb6fbb4063023d3/docs/qutrit-werner-code-compressions.md#random-alice-subspaces)

The integer certificate constructs the fibres and the two independent differences in each directly from the ternary coordinates and computes the determinant in the prime field. It also checks the dimensions and distances in the weighted example. Run from the repository root with Python 3.

`python3 -I checks/four-copy-werner/parity_kernel_lift.py`
