# Monotonicity along rays of finite planar sumsets

**Cole Dexter and GPT 6.2 Astra. Technical note.**

For a finite noncollinear real planar set $A$, put $t_h=\tau(hA)$, the triangle count of the sum of $h$ copies of $A$. We prove that $t_h/h^2$ is nondecreasing for the following seeds:

* the hull is a parallelogram, or more generally admits a face-to-face tiling by parallelograms whose vertices belong to $A$;
* $A$ consists of points on a line and one point off it;
* $A$ has at most four points;
* $A$ has no nontrivial rational affine dependence. For any seed the same monotonicity holds up to the first degree in which distinct multisets have equal sums, excluding that collision degree.

Each all-degree conclusion implies $\sqrt{t_{k+l}}\ge\sqrt{t_k}+\sqrt{t_l}$ for all positive $k,l$: multiply $\sqrt{t_{k+l}}/(k+l)\ge\sqrt{t_j}/j$ by $j$ for $j=k,l$ and add. No lattice or saturation assumption is imposed. Monotonicity for an arbitrary seed after its first collision remains open here. The [doubling equality case](self-doubling-powers.md) and the [eventual pair-of-powers bounds](iterated-summands.md) are earlier results. [Original planar triangulation problem](https://doi.org/10.1007/s00454-019-00131-9)

## Parallelogram tiles

Consider first a single tile $T=v_0+[0,1]u+[0,1]v$, with all four vertices in $A$. At level $h$ write $z=hv_0+xu+yv$, with $(x,y)\in[0,h]^2$; the four allowed corner additions carry the two indices to $(x+\epsilon,y+\delta)$ for any $\epsilon,\delta\in\{0,1\}$ in the level-$h+1$ chart. Split each coordinate into its residue $\theta\in[0,1)$ and its integer index. For fractional residue, the indices are $0,\ldots,h-1$. For zero residue they are $0,\ldots,h$.

Choose $U$ uniformly on $[0,1)$. On a fractional axis use the index $\lfloor hU\rfloor$. On an integral axis use $\lfloor hU+1/2\rfloor$. Thus fractional indices get mass $1/h$, while integral indices have mass $1/h$ in the interior and $1/(2h)$ at the two endpoints. At levels $h$ and $h+1$ use the same $U$; the index grows by zero or one. Take two independent variables for the two axes. For each fixed pair of residues the normalized mass of the occupied part $hA\cap hT$ cannot decrease: every sampled occupied site has an occupied successor, obtained by one of the four corner additions. Sum over all residue pairs occurring at either level; only finitely many enter.

Twice this mass equals $\tau(hA\cap hT)/h^2$. In fact, after multiplying by $2h^2$, an interior site counts twice, a noncorner side site once, and each of the four corners counts one half. All four corners occur, so this is exactly $2|hA\cap hT|-|(hA\cap hT)\cap\partial(hT)|-2$. In a conforming tiling take these counts on each dilated tile. Triangulate its occupied set, which includes all its corners. The two triangulations of adjacent tiles induce the same consecutive subdivision on the common side, using all the occupied seam sites. They therefore glue to give a triangulation of $hA$. Summing the local inequalities proves the first assertion. The argument applies even to sites in a tile produced from summands outside that tile.

## One line and an apex

For a finite real set $X$ with at least two sites normalize its ends to $0,1$, and write $b_j=(|jX|-1)/j$. This sequence is nondecreasing. The integral residue comprises all $0,\ldots,j$, giving the constant contribution one to $b_j$. Each nonzero residue has at most $j$ sites. If it has $c>0$ sites at level $j$, addition of $0$ and $1$ gives at least $c+1$ at level $j+1$. The comparison $(c+1)/(j+1)\ge c/j$ proves the claim after summing over residues.

Take $A$ to have base $X$ and a single apex at height one. At height $h-j$, the level-$h$ sumset consists of a translate of $jX$, including a singleton when $j=0$. Its simple hull is the dilated triangle, and both hull endpoints on every row are occupied. The Euler formula therefore gives

$$
       t_h=h b_h+2\sum_{j=1}^{h-1}j b_j .
$$

After division by $h^2$ the coefficients are probabilities. At every $j<h$ their cumulative mass through $j$ is $j(j+1)/h^2$, which decreases when $h$ grows; the cumulative mass through $h$ also decreases from one. The average of the nondecreasing $b_j$ cannot decrease, by summation by parts. If $X$ is an arithmetic progression, all $b_j$ coincide. Otherwise the inverse equality case of the ordered one-dimensional sumset bound gives $|2X|>2|X|-1$, hence $b_2>b_1$. The cumulative mass through $j=1$ strictly decreases at every step, so the normalized triangle count strictly increases throughout. [One-dimensional sumset equality, Theorem 2.2](https://arxiv.org/abs/1105.5153)

## Convex four-point seeds

Suppose all four sites are vertices. A nonzero affine integer relation, if one exists, is an integer multiple of a single primitive relation, because the homogenized coordinates have real rank three. Splitting its positive and negative parts gives disjoint exponent vectors $u,v$ of equal total degree $q\ge2$. If there is no relation put $q=\infty$. A degree-$h$ sum has a unique multiset representative not divisible by $u$: replace $u$ by $v$ until one of the $u$ coordinates is too small. Distinct such representatives cannot differ by any nonzero multiple of $u-v$. Thus $|hA|=\binom{h+3}{3}-\binom{h-q+3}{3}$, omitting the second term when $h<q$. Each boundary edge contains just the $h+1$ ordered sums of its endpoints, so there are $4h$ boundary sites in all. Hence before degree $q$ one has $t_h/h^2=2+h/3-1/(3h)$, strictly increasing. If $q<\infty$, from $h\ge q-1$ the same quantity equals

$$
 q-\frac{(q-2)^2}{h}+\frac{(q-1)(q-2)(q-3)}{3h^2} .
$$

The formulas agree at $h=q-1$. The latter expression is constant for $q=2$, the parallelogram case. For $q\ge3$ its derivative has the sign of $(q-2)^2h-2(q-1)(q-2)(q-3)/3$, bounded below by $q(q-1)(q-2)/3>0$ on this interval.

A three-point triangle is saturated in the lattice based on its two edges. For a four-point seed with triangular hull, a fourth boundary site gives a line and an apex. If the fourth site is interior, the seed is either saturated or in the exceptional one-point string at equality in the source's doubling theorem, so the [exact string calculation](self-doubling-powers.md#the-exceptional-string-and-all-its-powers) proves monotonicity. This completes the four-point claim.

## Distinct multiset sums

Fix a triangulation of the $n$ sites of $A$. In every dilated triangle take the triangular mesh of sums of its three vertices with nonnegative integer coefficients of total $h$. These meshes agree on shared edges, and their union has triangle count $h^2t_1$. Additional points cost two in the interior and one on the boundary by Euler. Suppose at degree $h$ every multiset sum has a unique multiset of summands. Then this also holds at all earlier degrees by adding copies of a fixed site. A site of $hA$ is outside the mesh exactly when the positive support $S$ of its multiset is not a face of the triangulation. Its weight $w(S)$ is one if $S$ lies on an exposed boundary edge, and two otherwise. The number of multisets with precisely that support is $\binom{h-1}{|S|-1}$, interpreted as zero for $|S|>h$. Thus

$$
 t_h-h^2t_1=\sum_{S\text{ not a face}}w(S)\binom{h-1}{|S|-1} .
$$

For $|S|\ge4$ each term divided by $h^2$ is nondecreasing in integer $h$. From $h\ge|S|$ it is a positive constant times $h^{|S|-3}\prod_{j=1}^{|S|-1}(1-j/h)$, and earlier values are zero. Write $u,v$ for the sum of the weights of the nonface pairs and nonface triples, respectively. A nonedge of the triangulation lies in $n-2$ nonface triples. Each has at least the edge's weight and receives at most three such incidences. Thus $3v\ge(n-2)u\ge2u$ for $n\ge4$. At $h\ge2$ the contribution of these pairs and triples to the normalized excess is

$$
 \frac{u(h-1)+v(h-1)(h-2)/2}{h^2}
     =\frac v2+\frac{u-3v/2}{h}+\frac{v-u}{h^2}.
$$

Its derivative has numerator $h(3v/2-u)+2u-2v\ge v$ and denominator $h^3$. The first step also has nonnegative excess, directly from the mesh. For $n=3$ the mesh comprises all sums. Consequently the ray is monotone as long as all multisets have distinct sums, and indefinitely when the sites have no rational affine relation.

## Why independent triangle residues cannot prove the general case

In a triangle chart the corner-addition transition for parallelograms fails even on an actual full residue class. Take $A=\{(0,0),(1,0),(0,1),(1/4,1/4)\}$ and use its hull triangle. Among sites of $hA$ with Cartesian residue $(1/4,1/4)$ modulo $\mathbb Z^2$, precisely $(i+1/4,j+1/4)$ with integers $i,j\ge0$ and $i+j\le h-1$ occur. The hull excludes all others, while one copy of $(1/4,1/4)$ and $h-1$ triangle vertices supply them all. Every such site is interior. Their normalized Euler weight is $2\binom{h+1}{2}/h^2=1+1/h$, strictly decreasing. The four-site theorem still applies to the complete set; a general triangle-based argument must transfer mass between classes or exploit additional summands.

[Exact checks on actual sums, residues, seam counts and the finite-degree formulas](../../checks/planar-triangulation/ray_monotonicity.py)
