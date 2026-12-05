# A filled polygon and any homothetic companion through scale two

**Cole Dexter and GPT 6.2 Astra. Technical note.**

Let $A$ consist of every site of a planar lattice $\Lambda$ in a nondegenerate convex polygon $P$ with vertices in $\Lambda$. Let $B$ be any finite set with hull a translate of $\lambda P$, where $0<\lambda\le2$. Then
$$
                  \sqrt{\tau(A+B)}\ge\sqrt{\tau(A)}+\sqrt{\tau(B)}.
$$
The result includes arbitrary omissions in the larger hull, even on every edge. Its new range is $1<\lambda<2$. The case $\lambda\le1$ follows from the filled-larger-summand result, and the endpoint $\lambda=2$ from the residue matching theorem. [Matolcsi–Ruzsa's conjecture](https://doi.org/10.1007/s00454-019-00131-9) · [Larger filled polygon](filled-homothetic-hulls.md) · [Factor two and residue matching](coarse-triangle-samples.md)

It suffices to prove the new range in the common lattice. If the two difference groups differ, the earlier shared-difference theorem proves the original weak inequality. Otherwise translate corresponding vertices to zero. The edge vectors of the two polygons belong to $\Lambda$ and are proportional, so $\lambda=l/k$ is rational. In lowest terms, corresponding vertices are $kv_i,lv_i$ with $v_i\in\Lambda$ by Bézout. Write $T$ for a triangle on vertices of the common base polygon and study a sparse $B\subseteq(lT)_\Lambda$ containing the three vertices, added to $A=(kT)_\Lambda$. We have $1\le k<l$ and $\delta=2k-l\ge1$. [Difference-group reduction](shared-difference-rigidity.md)

Write $D_X$ for the missing-site count in the hull, with weight one on the boundary and two in the interior. We prove
$$
                        D_{A+B}\le cD_B,\qquad c=1+k/l.           \tag{1}
$$
These linear estimates sum over a triangulation using only hull vertices. Local output triangulations agree on each seam, since each tile sum on its exposed seam uses only the matching two input edges. Inserting further global output sites can only increase the triangulation count. If $V$ is the doubled area of the base polygon in lattice units, (1) gives $\tau(A+B)\ge c\tau(B)+k(k+l)V$. Subtraction of the desired square leaves $(k/l)(\sqrt{\tau(B)}-l\sqrt V)^2$. In the new range and common lattice the inequality is strict when $B$ has any omissions. [Polygonal gluing and the deficit convention](coarse-triangle-samples.md#polygonal-seams-and-verification)

## Lower shadows of actual missing sites

Use the three homogeneous barycentric coordinates for $T$. At degree $h$ a lattice site has coordinates $n+\alpha$ of sum $h$, where $n$ has nonnegative integer entries and $0\le\alpha_i<1$. The residue $\alpha$ has integral degree $p=\sum\alpha_i$. If $n+\alpha$ at degree $l+k$ is missing from $A+B$, then $n_i\le l-1$ for every coordinate. Indeed if $n_i\ge l$, subtract the occupied large vertex $lv_i$ and the remainder is a site of $A$.

Inside the box $[0,l-1]^3$ consider all integer vectors $m\le n$ coordinatewise of sum $l-p$. Then $m+\alpha$ must be absent from $B$, because $n-m$ is a sum of $k$ corners of $T$. To count strictly interior omissions, require $n_i,m_i\ge1$ at the $z$ coordinates where $\alpha_i=0$. Subtract these lower bounds from both vectors: the capacity of such a coordinate becomes $l-2$ and the other capacities stay $l-1$. Let $N,N'$ be the numbers of integer vectors in this box at ranks $l-p-z$ and $l+k-p-z$ respectively. For the whole-site count take $z=0$ independently of the actual zero coordinates.

The normalized matching property of products of chains yields an output bound $N'h/N$, where $h$ is the corresponding number of input omissions. Indeed uniform points on both ranks admit a coupling with the lower point coordinatewise below the upper. An upper omission forces the coupled lower point to be missing. The three original vertices excluded by the whole zero-class input box are always occupied. For the general normalized matching theorem on such products, see Hsieh and Kleitman (1973). [Normalized Matching in Direct Products of Partial Orders](https://doi.org/10.1002/sapm1973523285)

Here is a direct proof of the coupling in the three-chain case. Suppose the first factors already admit a uniform adjacent-rank coupling and have rank sizes $s_i>0$ on their support $0\le i\le d$. Adjoin a chain of length $L$. The sum $i$ of the old coordinates in a uniform point of total rank $h$ has weights $s_i$ restricted to $[\max(0,h-L),\min(d,h)]$. At total rank $h+1$ both interval endpoints stay fixed or increase by one, so this sum stochastically increases. It is also stochastically at most the earlier sum plus one when the $s_i$ are log-concave. The support interval of the new sum lies to the left of the earlier shifted interval in both endpoints, and on their overlap the likelihood ratio $s_i/s_{i-1}$ decreases in $i$. After normalizing, the two mass functions therefore cross at most once, from positive to negative in their difference, proving the second ordering. Their quantiles at a shared uniform parameter give the new sum either unchanged or increased by one. Conditionally couple the old coordinates identically in the first case and by the adjacent-rank coupling in the second. The last coordinate then also stays fixed or rises by one, and conditional uniformity gives the required full uniform marginals. Start with a single chain; for two chains the rank sequence increases by ones, has a constant plateau, and decreases by ones, hence is log-concave as required in forming the third product. Composing the adjacent couplings reaches any larger nonempty rank.

## The five box counts and the two exceptional residue types

For all five required templates $N>0$ for $l\ge3$, which follows from $k<l$ and $2k-l\ge1$. Put $a=p+z$. The rank of degree $l+j-a$ is
$$
 {l+j-a+2\choose2}-z{j-a+3\choose2}_{+}
                     -(3-z){j-a+2\choose2}_{+},\qquad j=0,k,
$$
where a truncated binomial is zero for upper argument below two. There are no double-cap violations because $k\le l-1$ and at most $z$ capacities were reduced. Substitution gives the following exact slacks.

| Residue count | $(p,z)$ | $2[(l+k)N-lN']/k$ |
| --- | --- | --- |
| Zero, whole | $(0,0)$ | $l(\delta+9)-4$ |
| Degree one, whole | $(1,0)$ | $l(\delta+3)$ |
| Degree two, all interior | $(2,0)$ | $l(\delta-3)$ |
| Zero, strictly interior | $(0,3)$ | $l(\delta-3)+2$ |
| Degree one with a zero coordinate, strictly interior | $(1,1)$ | $l(\delta-1)$ |

A degree-one boundary residue contributes its whole-site and strict-interior omissions separately. Both slacks are nonnegative. We next account jointly for the possibly negative entries.

**Matched interior residues.** The degree-one interior residues have a bijection to the degree-two residues in which a pair $\gamma,\theta$ satisfies $\alpha_\theta=\alpha_\gamma+\alpha_\rho$ coordinatewise for a degree-one lattice representative $\rho$. This is the no-carry matching proved with the finite-group addition theorem. Denote the whole box counts of the two classes by $N_R,N'_R$ and $N_B,N'_B$ and their input missing fractions by $x_R,x_B$. The degree-one output misses at most $N'_R x_R$. The degree-two output misses at most $N'_B\min(x_B,x_R)$. For the second comparison, couple an upper vector $n$ of rank $l+k-2$ to a lower $m\le n$ of rank $l-1$ in the same unshifted box. If $m+\alpha_\gamma$ were occupied, the difference $(n-m)+\alpha_\rho$ would be a degree-$k$ site of the filled summand. Thus an upper omission forces a degree-one lower omission too. [Kneser–Hall matching](coarse-triangle-samples.md#matching-the-fractional-barycentric-coordinates)

The table gives $N'_R\le cN_R$, and $N'_R+N'_B\le c(N_R+N_B)$ because the two table entries sum to $2l\delta\ge0$. If $x_R\ge x_B$, apply the first inequality to $x_R-x_B$ and the second to $x_B$. If $x_R<x_B$, apply the second to $x_R$. In both cases the sum of the output holes is at most $c(N_R x_R+N_B x_B)$. All sites here have physical weight two, preserving the inequality.

**Whole and interior counts of the zero class.** Its missing whole-site count $h$ is at least its missing interior count $i$. Write $\beta_0,\beta_I$ for the corresponding $N'/N$. The first table row gives $\beta_0\le c$. For $l\ge4$ we also have $\beta_0+\beta_I\le 2c$. Indeed the rank denominators are $N_0=(l^2+3l-4)/2$ and $N_I=(l-1)(l-2)/2$. The desired inequality after clearing positive factors is
$$
 [l(\delta+9)-4]N_I+[l(\delta-3)+2]N_0\ge0.
$$
The left side increases in $\delta$ and at $\delta=1$ equals $(l-1)(4l^2-15l+8)>0$ for $l\ge4$. Apply the two bounds to $h-i$ and $i$ to obtain $\beta_0 h+\beta_I i\le c(h+i)$.

At $l=3$ the only case is $k=2$. Missing zero-class output sites can only have $n$ a permutation of $(2,2,1)$, since all coordinates are at most two. If even one such point is missing, the input is missing its center $(1,1,1)$ and at least four boundary parents, which for this order are $(1,2,0),(2,1,0),(2,0,1),(0,2,1)$. Thus all zero-class output deficit is at most six while its input deficit is at least six. This completes (1). This scale-band argument applies up to a factor of two.

[Finite rank calculations, normalized matchings and actual sumsets](../../checks/planar-triangulation/homothetic_scale_band.py)

From the repository root, run `python3 -B checks/planar-triangulation/homothetic_scale_band.py`. It checks 3,087 adjacent rank couplings, the five rank formulas at 1,560 scale pairs, and 418 actual triangular sumsets, 181 of which have holes. The separate quadrilateral calculation gives 88 filled sites, 22 sparse sites, and 551 distinct sums. Its weighted deficit decreases from 387 to 34.
