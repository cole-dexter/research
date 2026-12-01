# Universal Schur anchors for four-qutrit stabilizer states

Cole Dexter and GPT 6.2 Astra · [Four-copy investigation](../four-copy-werner.md)

Let $H=I-|\Omega\rangle\langle\Omega|/2$ on two qutrits, where $\Omega=\sum_{j=0}^2|jj\rangle$, and let $M=H^{\otimes n}$ with Alice's and Bob's tensor factors grouped. Write $\Gamma$ for transpose on Alice. We certify the endpoint quadratic form $\langle\mathrm{vec}(C),M\,\mathrm{vec}(C)\rangle$ on a family of rank-at-most-two matrices with unrestricted co-range.

**Four copies.** Every plane containing a pure four-qutrit stabilizer state $p$, or its image under arbitrary single-site unitaries and a permutation of copies, has nonnegative compression $M|_{L\otimes B}$. The second vector spanning the plane is arbitrary. If $p$ has no single-site tensor factor, every such plane in fact has compression at least $I/1600$. The same results apply with range and co-range interchanged, by adjoint symmetry of the quadratic form.

**Any number of copies.** The inequality holds on every plane containing a product, over disjoint blocks, of pure stabilizer states on at most four qutrits each, with local unitaries as above. Each four-qutrit block lacking a single-site factor may even be replaced by any normalized, potentially nonstabilizer vector within Euclidean distance $1/2{,}000{,}000$ up to phase. This still leaves planes outside the certified class, including the previously constructed open families of anchor-free planes.

## Schur reduction and earlier work

For a normalized $p$, put $V=p\otimes I$, $D_p=V^* M V$, $R_p= M V D_p^{-1} V^* M$, and $A=M^\Gamma=(I-F/2)^{\otimes n}>0$ with $F$ the one-copy swap. For any Bob vector $v$, $\langle p,v|M|p,v\rangle=\langle\bar p,v|A|\bar p,v\rangle\ge 2^{-n}\|v\|^2$. In particular $D_p\ge 2^{-n} I$. The Schur complement of $D_p$ in the row frame $(p,u)$ is $\langle u|(M-R_p)|u\rangle$. Thus
$$
Y_p=A-R_p^\Gamma\succeq0
$$
suffices for nonnegativity for every choice of $u$. Because $(M-R_p)V=0$ and $M-R_p$ is Hermitian, $Y_p$ kills $\bar p\otimes B$. Simultaneously acting on Alice by $U=\bigotimes_j U_j$ and on Bob by $\overline U$ preserves $M$, so the certificate and its spectrum respect local unitaries and site permutations.

Mishra and Senthilkumar developed this anchor test from the product-plane argument of Wu and Zou. They proved the tensor criterion (Proposition 10), strict anchors built from qutrit Bell pairs and three-site GHZ states (Theorem 12), and the implication from a Schur gap $g$ to a plane margin $2^{-n-1}g$. Their argument allows unrestricted opposite support, and they gave examples of anchor-free planes. [Mishra–Senthilkumar, sections 1, 2 and 5](https://github.com/anshM123/werner-npt-research/blob/cdbaf899902c0541e652c70451ea8f355e5208be/support-and-projector-notes/NOTES.md#5-universal-anchors)

Lluis Eriksson's 25 October 2026 working paper credits the signed Schur construction to Wu and Zou. Its Theorem 1 proves a strict bound for every support plane containing a tensor product of Bell pairs (equal dimensions $d\ge3$ in each pair) and three-qutrit GHZ triples. Corollary 2 gives explicit perturbation radii. This includes the four-qutrit product of two Bell pairs. [Eriksson, Theorem 1 and Corollary 2, version 1](https://airr.science/papers/ARR-2026-16NB5DD5M18TTBET/versions/v1/ARR-2026-16NB5DD5M18TTBET-v1.pdf#page=2)

On 28 November 2026, Qijian Xiong proved a plane margin of $361/107736$ at every absolutely maximally entangled four-qutrit anchor and $361/846400$ within anchor distance $1/19200$. His Theorems 4.3 and 4.4 construct a common completely positive interpolant on each of the 3,240 planes spanned by two members of one specified basis of 81 such states, and on nearby planes. Theorem 2.6 then allows one more arbitrary direction in the range. His Theorem 6.1 also covers weighted three- and four-site GHZ anchors. In the census below, the four-site star is locally equivalent to GHZ, and the weighted four-cycle is absolutely maximally entangled. For the latter, the cross-adjacency determinants of the three two-versus-two cuts are $1,2,1$ in $\mathbf F_3$, so the graph phases give a maximally mixed reduction on each pair. The census supplies one exact two-sign certificate and orbit-by-orbit kernel counts for all seven graph classes, including the four-site path. [Xiong, Theorems 2.6, 4.2–4.4 and 6.1](https://doi.org/10.5281/zenodo.24627728)

The public NPTEnt notes of 29 November 2026 also prove nonnegativity for any number of copies when the support plane contains a tensor product of arbitrary one- and two-qutrit vectors on disjoint sites. This covers the two-pair class with an arbitrary second vector. Their AKLT result assumes the whole Alice support lies in a specified four-dimensional boundary space and allows arbitrary Bob vectors. [NPTEnt, one- and two-site anchors](https://github.com/LionSR/NPTEnt/blob/e1b34c52afcc15eb095a03673eb6fbb4063023d3/docs/qutrit-werner-schur.md) · [NPTEnt, AKLT boundary spaces](https://github.com/LionSR/NPTEnt/blob/e1b34c52afcc15eb095a03673eb6fbb4063023d3/docs/qutrit-werner-matrix-product.md#L65-L75)

## Fourier blocks

Take $E=\mathbf F_3^4$ and $\omega=e^{2\pi i/3}$. For a symmetric zero-diagonal adjacency matrix $G$, define $Q(x)=x^TGx/2$ in $\mathbf F_3$ and
$$
\psi_s(x)= \omega^{Q(x)+s\cdot x}/9,\qquad p=\psi_0 .
$$
These 81 vectors form an orthonormal basis. The physical Weyl matrix $X^aZ^b$ has normalized vectorization $\mathrm{vec}(X^a Z^b)/9$ and eigenvalue $\lambda(a,b)=(-1/2)^{|\{j:a_j=b_j=0\}|}$ under $M$. Direct substitution gives $\langle \psi_s|X^aZ^b|\psi_t\rangle=0$ unless $s-t=b-Ga$, in which case it equals $\omega^{-Q(a)-s\cdot a}$. Consequently, in the basis labelled $(s,t)$ corresponding to $\psi_s\otimes\bar\psi_t$,
$$
 M_{s,t;s',t'}=\mathbf 1_{s-t=s'-t'} f_{s-t}(s'-s),\qquad
 f_\delta(z)=\frac1{81}\sum_{a\in E}\lambda(a,\delta+Ga)\omega^{z\cdot a}.
$$
Thus $D_p$ is diagonal in Bob's conjugate graph basis with entries $f_{-t}(0)>0$. Inside the fixed $s-t=\delta$ sector, $R_p$ is the outer product of the column of $M$ at $(0,-\delta)$ with itself, divided by $f_\delta(0)$.

In the basis $\bar\psi_s\otimes\bar\psi_t$, partial transpose on Alice exchanges the old row indices $s$ and $s'$. Hence $A\pm R_p^\Gamma$ preserve $h=s+t$. The $81\times81$ matrix in this sector has entries
$$
f_\delta(s-s')\ \pm\ \frac{f_\delta(-s') f_\delta(s)}{f_\delta(0)},\qquad \delta=s+s'-h .
$$
At the minus sign, row and column $s=0$ vanish. Relabelling $a\mapsto-a$ yields $f_{-\delta}(-z)=f_\delta(z)$, so $s\mapsto-s$ identifies sectors $h$ and $-h$ by a permutation. Only 41 sectors require an independent test.

## Exact arithmetic and verification

Bahramgiri and Beigi's Lemma 7 gives a graph-state representative for every pure odd-prime-dimensional stabilizer state, up to local Clifford equivalence. Their Theorem 5 implements local Clifford graph equivalence by single-vertex scalings and weighted local complementations. Permuting consecutive vertices supplies all site permutations. The 729 four-site ternary edge assignments decompose as follows. Edge labels are listed in order $12,13,14,23,24,34$. [Bahramgiri–Beigi, arXiv:quant-ph/0610267](https://arxiv.org/abs/quant-ph/0610267)

| Edge labels | Graph type of representative | Orbit | Complex nullity of $Y_p$ per sector |
|---|---|---:|---:|
| 000000 | Four isolated vertices | 1 | 16 |
| 000001 | One edge and two isolates | 12 | 4 |
| 000011 | Three-site path and one isolate | 80 | 2 |
| 001011 | Four-site star | 48 | 1 |
| 001100 | Two disjoint edges | 12 | 1 |
| 001101 | Four-site path | 456 | 1 |
| 011120 | Weighted four-cycle | 120 | 1 |

Exact arithmetic gives $A+R_p^\Gamma\succ I/200$ for every representative. For the last four classes, $Y_p$ exceeds $I/50$ on the perpendicular complement of its forced kernel. The first three classes satisfy $Y_p\succeq0$. These classes have isolated sites. Conversely, the four graph representatives without isolates have mixed single-site marginals, as follows by summing their graph phases over a nonzero neighbor. Having a pure single-site marginal is invariant under each allowed equivalence. Hence the last four rows are exactly the stabilizer states with no single-site factor. The four-site plane margin follows by applying the above earlier Schur gap bound with $g=1/50$.

The script writes $1296 f_\delta(z)=a+b\omega$ with integer $a,b$, using $1+\omega+\omega^2=0$. A least common multiple clears the positive real denominators. An Eisenstein Hermitian matrix with entry matrices $U+\omega V$ has real quadratic form in coordinates $x+\omega y$ given by one half the matrix
$$
\begin{pmatrix}2U-V&-U-V\\-U+2V&2U-V\end{pmatrix}.
$$
In these coordinates the identity form has twice-Gram matrix $\left(\begin{smallmatrix}2I&-I\\-I&2I\end{smallmatrix}\right)$. The verifier subtracts the claimed gap using this Gram matrix, clears denominators, and splits the exact matrix into its disconnected components. It computes and checks every coefficient of $\det(xI+K)$ with FLINT integer arithmetic. A real symmetric $K$ is positive semidefinite if and only if all these coefficients are nonnegative. One direction follows by factoring into $x+\lambda_j$, the other because a monic polynomial with nonnegative coefficients has no positive root. The order of vanishing at zero gives nullity; realification doubles complex nullity. Integer array operations preceding FLINT have explicit overflow bounds.

## Moving inside the Werner line

The same plane conclusions extend to $H_t=I-t|\Omega\rangle\langle\Omega|$ for every $0\le t\le1/2$. For the qutrit depolarizing map $\mathcal D_\lambda(X)=\lambda X+(1-\lambda)\operatorname{tr}(X)I/3$, choose $\lambda=5t/(3-t)\in[0,1]$. Then $(\mathrm{id}\otimes\mathcal D_\lambda)(H)=(5+\lambda)H_t/6$. Applying the product of these completely positive maps on Bob commutes with compression to any fixed Alice plane and preserves positivity. Because the maps are unital and $6/(5+\lambda)\ge1$, the four-copy $I/1600$ margin persists there as well.

## Tensor products and perturbations

Set $T_p=A^{-1/2}R_p^\Gamma A^{-1/2}$. Both signs above prove $-I\preceq T_p\preceq I$. Every $T_p$ has eigenvalue one because $Y_p$ kills $\bar p\otimes B$, and $T_{p\otimes q}=T_p\otimes T_q$. A stabilizer block on fewer than four sites pads by pure single-site stabilizers to four sites. Since the padding has an eigenvalue one, the padded contraction implies that the original block is a contraction. Tensoring any such contractions gives the any-copy conclusion.

For the perturbation statement, normalize $p,q$ and align phases so $\|p-q\|=\varepsilon$. For four copies $\|M\|=1$, $D_p,D_q\succeq I/16$, and $\|D_p-D_q\|\le2\varepsilon$. The inverse identity and the definition of $R$ give $\|R_p-R_q\|\le(32+512)\varepsilon$. Each $R$ has rank at most 81. Partial transpose preserves the Frobenius norm, so
$$
\|(R_p-R_q)^\Gamma\|\le \sqrt{162}\,544\varepsilon <7072\varepsilon .
$$
For vectors in $(\bar q\otimes B)^\perp$, the squared projection onto $\bar p\otimes B$ is at most $\varepsilon^2$ times their squared norm. The minus form of $q$ thus has gap at least $(1-\varepsilon^2)/50-7072\varepsilon$ on its forced-kernel complement. The plus form has gap at least $1/200-7072\varepsilon$ on the whole space. Both bounds are positive at $\varepsilon\le1/2{,}000{,}000$ for each of the final four classes. Their perturbations can therefore replace any number of the stabilizer factors in the tensor conclusion.

## Replay

The exact replay uses Python 3, NumPy 2.3.5 and python-flint 0.9.0. The physical-coordinate cross-check uses only NumPy. From the repository root, run the following in a Python environment. [Exact verifier](../../checks/four-copy-werner/stabilizer-anchors/verify.py) · [Graph and Fourier calculations](../../checks/four-copy-werner/stabilizer-anchors/anchors.py) · [Physical-coordinate cross-check](../../checks/four-copy-werner/stabilizer-anchors/physical_audit.py)

```sh
python -m pip install numpy==2.3.5 python-flint==0.9.0
cd checks/four-copy-werner/stabilizer-anchors
OPENBLAS_NUM_THREADS=1 python verify.py
OPENBLAS_NUM_THREADS=1 python physical_audit.py
```

The exact verifier exhausts seven graph orbits, two signs, and 41 independent sectors per sign. The physical-coordinate checker computes physical four-copy trace/insertion operators and inverses in computational coordinates and compares 560 deterministic test pairs against the two Fourier formulas. Its largest observed absolute error was below $7\times10^{-16}$. This floating-point cross-check is independent of the characteristic-polynomial certification.
