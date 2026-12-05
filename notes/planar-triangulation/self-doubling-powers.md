# Iterated sums at equality in the planar doubling theorem

Cole Dexter and GPT 6.2 Astra · technical note · December 2, 2026

Let $A$ be a finite noncollinear subset of the real plane. Write $hA$ for sums of $h$ elements of $A$, with repetition, $P=\operatorname{conv}A$, and $\tau(A)$ for the number of triangles in a triangulation using all its points. Say that $A$ is saturated if it consists of all the points of $P$ in a translate of a planar lattice. Let $D_h=\tau(hA)-h^2\tau(A)$.

1. Every $D_h$ is nonnegative. For $h\ge3$, $D_h=0$ holds precisely for saturated $A$. Every nonsaturated $A$ satisfies the sharp bound $D_h\ge(h-1)(h-2)$.
2. If $D_2>0$, then $D_h\ge(h-1)^2$ for $h\ge2$. An extra point in the interior of $2P$ outside the subdivided mesh described below strengthens this to $h(h-1)$.
3. If $D_2=0$, the original Brunn–Minkowski triangulation inequality holds between $kA$ and $lA$ for **every** pair of positive integers $k,l$. It is strict for nonsaturated $A$ whenever $k+l\ge3$.

The planar doubling theorem and its equality classification are due to Böröczky, Matolcsi, Ruzsa, Santos and Serra. We use their Theorem 2, including its exceptional triangular configuration. The mesh below extends their degree-two construction in Lemma 13. Earlier work of Böröczky, Santos and Serra on the Matolcsi–Ruzsa bound classifies extremality for the cardinality of iterated sumsets. [Cardinality theorem of Böröczky, Santos and Serra](https://arxiv.org/abs/1307.6316) The [complete planar proof](../../papers/planar-triangulation-inequality.md) treats arbitrary finite noncollinear summands. [Original paper, Theorem 2](https://arxiv.org/pdf/1812.04117#page=3) · [Journal version](https://doi.org/10.1007/s00454-019-00131-9) · [Earlier project result on sufficiently large multiplicities](iterated-summands.md)

## Refining one triangulation

Fix any triangulation of $A$. In each dilated triangle $h\Delta$, place the points whose three barycentric coefficients relative to the **original** triangle are nonnegative integers with sum $h$. The ordinary triangular subdivision has $h^2$ faces. Adjacent triangles agree on shared edges, so their union gives a triangulated set $G_h\subseteq hA$ with exactly $h^2\tau(A)$ triangles and hull $hP$. For any two finite sets with the same two-dimensional hull, adding a site increases $\tau$ by one on the boundary or two in the interior. This follows from the planar Euler formula $\tau(X)=2|X|-|X\cap\partial\operatorname{conv}X|-2$. Hence $D_h$ is the weighted count of sites outside $G_h$.

If $D_2>0$, fix $z\in 2A\setminus G_2$ and an original triangle $\Delta$ with $z\in2\Delta$. Add to $z$ each of the $\binom h2$ sums of $h-2$ vertices of $\Delta$, counting distinct multisets. These points are distinct by affine independence. A noninteger coefficient of $z$ stays noninteger after addition, so each point lies outside the local mesh and hence the global mesh, even on a shared edge. If $z$ lies inside $2P$, all these sites are interior to $hP$. Otherwise $z$ lies in the relative interior of a unique boundary edge, since the hull vertices belong to the mesh. A translate on the boundary requires every added vertex to lie on the corresponding exposed edge of $P$. At most two vertices of $\Delta$ do so, giving at most $h-1$ boundary translates, also when $h=2$. The Euler weights give assertion 2.

If $A$ is saturated, each triangle of a triangulation of $A$ is a lattice triangle containing no lattice sites other than its vertices. Pick's theorem gives normalized area one for each such triangle, so its two edge vectors from a vertex form a lattice basis. Every lattice site in $h\Delta$ is then in its subdivided mesh. Thus $hA=G_h$ and $D_h=0$ for every $h$.

## The exceptional string and all its powers

It remains to treat a nonsaturated $A$ with $D_2=0$. By the cited equality classification, it is an affine image of
$$
 A=\{0,u,2u,\ldots,mu,e_1,e_2\},\qquad
 u=(\alpha,\beta),\quad \alpha,\beta>0,\quad m(\alpha+\beta)<1,\quad m\ge1 .
$$
The triangular hull has just three occupied boundary sites and $m$ interior sites, so $\tau(A)=1+2m$. Let $q$ be the least positive integer with $qu\in\mathbb Z^2$ when one exists, and set $q=\infty$ otherwise. If finite, write $qu=(a,b)$, where $a,b\ge1$ and $q>m(a+b)\ge2m$.

Every point of $hA$ has the form $ie_1+je_2+tu$ with nonnegative integer coefficients and $i+j+\lceil t/m\rceil\le h$. Conversely these inequalities suffice, since $t$ is representable by $\lceil t/m\rceil$ integers from $1$ to $m$, and zero is available. In the finite case replace $qu$ by $ae_1+be_2$ until $0\le t<q$. This preserves admissibility since $q/m>a+b$. The resulting labels are unique, by the definition of $q$ and the independence of $e_1,e_2$. For $q=\infty$ the original labels are already unique.

The $t=0$ layer is the full integer triangle of side $h$, with $3h$ boundary sites. Every positive $t$ gives strictly positive coordinates whose sum is less than $h$, so all other sites are interior. With $j_t=\lceil t/m\rceil$ the exact count is
$$
 \tau(hA)=h^2+
 2\sum_{t=1}^{\min(q-1,mh)}\binom{h-j_t+2}{2}.
$$
In this sum the first $m$ layers have $j_t=1$, the next $m$ have $j_t=2$. Their combined contribution is $2mh^2$, taking the second block as zero at $h=1$. For each further $t<q$, its contribution to $D_h/h^2$ is zero for $h<j_t$, and for $h\ge j_t$ is
$$
 \left(1-\frac{j_t-1}{h}\right)\left(1-\frac{j_t-2}{h}\right).
$$
Since $j_t\ge3$, each term is nondecreasing and is strictly increasing from its first positive value onward. For $q\ge2m+2$, including $q=\infty$, the first remaining layer alone contributes $(h-1)(h-2)$ to $D_h$ for $h\ge3$. It makes $\tau(hA)/h^2$ strictly increase at every integer step from $h=2$ onward.

For finite $q$, the difference group is the lattice $\mathbb Z^2+\mathbb Zu$, of covolume $1/q$, since its quotient by $\mathbb Z^2$ has $q$ elements. Its full site set in $P$ has $q$ triangles by Pick's theorem. It equals $A$ exactly when $q=1+2m$, by the Euler weights for extra sites. Any affine lattice witnessing saturation contains this difference group after translation by the site $0$. For infinite $q$ the difference group cannot lie in a lattice, as any lattice containing $\mathbb Z^2$ has finite index over it. This proves assertion 1. The choice $u=(1,1)/(2m+2)$ realizes the claimed gap with equality for every $h\ge3$ and every $m\ge1$, since there is exactly one remaining layer.

Finally, for $D_2=0$ the function $F(h)=\sqrt{\tau(hA)}/h$ is nondecreasing. It is constant when $A$ is saturated. Otherwise it is constant from $1$ to $2$ and strictly increasing thereafter. Multiply $F(k+l)\ge F(k)$ and $F(k+l)\ge F(l)$ by $k$ and $l$ respectively and add. Since $kA+lA=(k+l)A$, the result is assertion 3 with the stated strictness.

The proof uses written planar geometry and exact counting. The independent enumeration compares the formulas to actual Minkowski sums in integer coordinates and checks the sharp family and the strengthened mesh bound on examples. [Reproducible integer check](../../checks/planar-triangulation/self_doubling_powers.py)
