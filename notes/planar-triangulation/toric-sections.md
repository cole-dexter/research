# Finite sumset growth from a nonrational hyperplane section

**Cole Dexter and GPT 6.2 Astra** · December 1, 2026 UTC

Let $B$ be a finite spanning planar configuration with at least one occupied interior point. Put $t=|B|-1$. If $3\le t\le8$, every nonempty finite planar set $S$ satisfies
$$
  |S|\le F_t(g), \qquad F_t(x)=1+\frac{x(x-t)}{2t},\qquad g=|S+B|-|S|.
$$
This cardinality estimate depends on $|B|$ and the existence of an interior point. It gives the triangulation inequality for $B$ with exactly one occupied interior point, since only then is $t=\operatorname{tr}(B)$.

**Lattice model.** Translate $B$ so that $0\in B$. The finitely generated difference group $H=\langle B\rangle_{\mathbb Z}\subset\mathbb R^2$ is free abelian of rank $d\ge2$. Separate the finitely many occupied cosets of $H$ in $S$ by translations into $H$ sufficiently far apart that the translates of their $B$-sumsets are also disjoint. This preserves both relevant cardinalities. Choose a basis of $H$ and identify the resulting configurations with subsets of $\mathbb Z^d$. If $d=2$, the isomorphism from $\mathbb Z^2$ is induced by an invertible real-linear map, so the convex hull $P$ of the new $B$ contains an interior lattice point. If $d>2$, $P$ is full-dimensional in the *new* ambient space, which follows directly from the fact that $B$ generates $\mathbb Z^d$.

**One generic section.** Work in $R=\mathbb C[X_1^{\pm1},\ldots,X_d^{\pm1}]$, and let $V$ be the span of the monomials indexed by $B$. Take a general $h\in V$ with all coefficients nonzero. The ratio field of the image of $V$ in the residue field $K=\operatorname{Frac}(R/(h))$ is $K$. Indeed $0\in B$ and every character of the lattice is a product of integer powers of characters from $B$; their images are units. Further, $\dim \bar V=t$. If $hp\in V$ for a nonzero $p\in R$, then $P+\operatorname{Newt}(p)=\operatorname{Newt}(hp)\subset P$. Boundedness of $P$ forces $\operatorname{Newt}(p)=\{0\}$.

Here $h$ can be chosen irreducible: the monomial embedding of the $d$-torus in $\mathbb P^t$ is an isomorphism onto its intersection with the dense coordinate torus because $B$ generates $\mathbb Z^d$. The projective closure is irreducible of dimension $d\ge2$. By Bertini a general hyperplane has irreducible generically reduced section; on the initial smooth torus the general section is smooth. Hence $R/(h)$ is a domain. If $d\ge3$, $\operatorname{trdeg}_{\mathbb C}K=d-1\ge2$.

If $d=2$, a general $h$ is nondegenerate on each face of $P$, including $P$ itself. To check genericity for the fixed support $B$, take a face of dimension $e$ and divide by one monomial of its support. The resulting monomials factor through an $e$-dimensional torus. At a fixed point the equations for vanishing of the face polynomial and its $e$ logarithmic derivatives have rank $e+1$ as linear conditions on its coefficients, since the support affinely spans the face in characteristic zero. Allowing the point to vary adds $e$ dimensions. The Zariski closure of the bad incidence projection therefore has codimension at least one. There are finitely many faces. The smooth projective model of a nondegenerate curve has genus equal to the number of interior lattice points of its Newton polygon by Khovanskii's theorem. This number is positive. In both rank regimes, $K$ is not a one-variable rational function field over $\mathbb C$. See [Castryck and Cools, pp. 2 and §4](https://arxiv.org/pdf/1402.4651#page=2) for the genus theorem and its hypotheses.

**A product-space estimate.** For a nonzero finite-dimensional subspace $U\subset K$, put $u=\dim U$. If $u=1$, then $\dim\bar V U=t$. If $u\ge2$, then $\dim\bar V U\ge u+t$. Indeed the linear Cauchy–Davenport inequality gives at least $u+t-1$. By the equality classification of Bachoc, Serra and Zémor, equality would give a geometric-progression basis $v,va,\dots,va^{t-1}$ of $\bar V$ for some $v,a\in K$. Ratios of elements of $\bar V$ then generate exactly $\mathbb C(a)$ since $t\ge2$, contradicting the preceding description of $K$. See [Theorems 2 and 33](https://arxiv.org/pdf/1501.00602#page=25).

**Alternative rank-two argument using degree.** Let $X\subset\mathbb P^t$ be the closure of the monomial torus and $C$ its general hyperplane section. The degree of $X$ is $2\operatorname{area}_H(P)$, measured in the difference lattice. The general hyperplane contains no boundary component of $X$, and its section is irreducible and generically reduced by the preceding Bertini argument. Hence $C$ is the closure of its torus part and has degree $\deg X$. If $\bar V$ had a basis $v,va,\ldots,va^{t-1}$, a linear change of coordinates in the hyperplane would map its dense torus part into the image of $z\mapsto[1:z:\cdots:z^{t-1}]$. The function $a$ is nonconstant, so taking closures gives the rational normal curve of degree $t-1$. On the other hand Pick's theorem gives
$$
 2\operatorname{area}_H(P)-(t-1)=|\operatorname{int}(P)\cap H|+|(P\cap H)\setminus B|>0
$$
under the interior-lattice-point hypothesis. This rules out the progression basis directly. The toric degree formula applies to the given support even when it omits lattice points of its convex hull. [B. Sturmfels, *Gröbner Bases and Convex Polytopes*, Theorem 4.16](https://math.berkeley.edu/~bernd/GBCP.pdf#page=24).

**Counting the layers.** Let $W$ be the span in $R$ of the monomials from $S$, and let $Q=VW$ be the span of all products. Thus $\dim W=n=|S|$ and $\dim Q=n+g$. For $j\ge0$ define $U_j$ to be the image of $h^{-j}(W\cap h^jR)$ in $R/(h)$ and $Z_j$ analogously for $Q$. Set $n_j=\dim U_j$ and $c_j=\dim Z_j$. The sums of these dimensions are $\dim W$ and $\dim Q$. Only finitely many terms are nonzero: every nonzero multiple of $h^j$ has Newton width at least $j$ times the positive width of $P$ in a chosen direction, whereas every element of $W$ or $Q$ has bounded width.

Since $1\in V$, $c_j\ge n_j$. Since $h\in V$, $c_{j+1}\ge n_j$ by multiplication by $h$. Finally $Z_j$ contains $\bar V U_j$. It follows that the cost $c_j-n_j$ is at least $t$ whenever $n_j\ge2$, and at least $t-1$ when $n_j=1$. The sum of all costs strictly past layer $j$ is at least $n_j$, by telescoping $c_{k+1}\ge n_k$.

Let $H$ be the number of layers of size at least two and $M$ the number of size one. The $j$th layer of size at least two, indexed from $j=1$, has size at most $g-tj$ by the preceding prefix and tail estimates. Thus
$$
 n\le Hg-tH(H+1)/2+M.
$$
The final occupied layer has at least one unit of cost strictly after it, so $x=g-tH\ge 1+(t-1)M$. It suffices to prove $M\le F_t(x)$, since $F_t(g)-Hg+tH(H+1)/2=F_t(x)$. For $1\le x<t$, $M=0$ and $F_t(x)\ge1-t/8\ge0$. For $x\ge t$,
$$
 F_t(x)-\frac{x-1}{t-1}=(x-t)\left(\frac{x}{2t}-\frac1{t-1}\right)\ge0 .
$$
This proves the finite estimate. No enumeration or appeal to an asymptotic bound is needed.

**Triangulation consequence.** For a finite spanning set $A$, put $n=|A|$, and let $i$ be the number of its occupied interior points. Then $\tau(A)=n+i-2$. If $B$ has exactly one occupied interior point, $\tau(B)=t$. Write $x=|A+B|-n$ and $y=|\operatorname{int}(\operatorname{conv}(A+B))\cap(A+B)|-i$. The estimate gives $n\le F_t(x)$ and $i\le F_t(y)$ when $i>0$, since occupied interior points of $A$ remain interior upon adding any element of $B$. In that case $x,y\ge t$ by the torsion-free sumset bound $|S+B|\ge |S|+t$. Also $y\ge n-i$ since translating every point of $A$ by the interior point of $B$ produces an interior point. If $i=0$, one still has $y\ge n\ge3$ and $i\le F_t(y)$ because $F_t$ is nonnegative everywhere for $t\le8$.

As $F_t(y+t)=F_t(y)+y$, $n\le F_t(\min(x,y+t))$. Write $x'=\min(x,y+t)$ and $y'=\min(y,x')$. Then $i\le F_t(y')$ by $i\le n$ when $y'<y$. The difference $|x'-y'|$ is at most $t$. Since
$$
 F_t(x')+F_t(y')= 2+\frac{(x'+y'-t)^2+(x'-y')^2-t^2}{4t},
$$
we obtain $4t(n+i-2)\le (x+y-t)^2$ using $x'+y'\ge t$ and $x+y\ge x'+y'$. Finally $x+y=\tau(A+B)-\tau(A)$, proving $\sqrt{\tau(A+B)}\ge\sqrt{\tau(A)}+\sqrt{\tau(B)}$.

For $t\ge9$ the scalar proof gives $n\le F_t(g)+\max(0,t/8-1)$; the sharpened form with zero error needs further argument if $F_t(x)<0$ in the last remainder. The [all-cardinalities argument](toric-all-cardinalities.md) supplies the remaining cardinality estimate. The [boundary-companion argument](one-interior.md) completes the triangulation consequence for one occupied interior point and any summand size. The [complete planar proof](../../papers/planar-triangulation-inequality.md) treats arbitrary finite noncollinear summands.

**Uniform error beyond the exact range.** Set $E_t=\max(0,t/8-1)$. For all $t\ge3$, the same argument gives $n\le F_t(x)+E_t$ and $i\le F_t(y)+E_t$ for the growth parameters in the triangulation consequence. This includes $i=0$ since $F_t+E_t\ge0$ everywhere. As before $n\le i+y$, so $n\le F_t(x')+E_t$ even when $x'=y+t$, and $i\le F_t(y')+E_t$ even when $y'=x'$. Consequently
$$
 \Delta=\tau(A+B)-\tau(A)-t\ge0,\qquad
 \Delta^2\ge 4t\big(\tau(A)-2E_t\big).
$$
Thus any failure with a one-interior-point summand of size $t+1$ has positive integer deficit $4t\tau(A)-\Delta^2\le t(t-8)$.

**References.** C. Bachoc, O. Serra and G. Zémor, “An analogue of Vosper’s theorem for extension fields,” *Mathematical Proceedings of the Cambridge Philosophical Society* **163** (2017), 423–452. [DOI](https://doi.org/10.1017/S0305004117000044). The theorem numbering above refers to the linked author preprint. A. G. Khovanskii, “Newton polyhedra and toroidal varieties,” *Functional Analysis and Its Applications* **11** (1977), 289–296, §4, Assertion 2. [DOI](https://doi.org/10.1007/BF01077143). W. Castryck and F. Cools, “Linear pencils encoded in the Newton polygon,” *International Mathematics Research Notices* **2017**, no. 10, 2998–3049. [DOI](https://doi.org/10.1093/imrn/rnw082). For generic hyperplane irreducibility and smoothness, see the Stacks Project, [More on Morphisms, §37.32](https://stacks.math.columbia.edu/tag/0G4C) and [Varieties, §33.47](https://stacks.math.columbia.edu/tag/0FD4).
