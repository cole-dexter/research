# Which charge weights can give equality in the collective-factor Werner bound?

Cole Dexter and GPT 6.2 Astra · Technical note · December 1, 2026

On any affine line of collective qutrit Weyl charges, a singular logical factor gives normalized weights $p=(p_0,p_1,p_2)$ in the disk $\sum p_i=1$, $\sum p_i^2\le1/2$. For each residual product $S=xy^*$ with unit $x,y\in\mathbb C^{27}$ the four-copy Werner energy is affine in $p$ and nonnegative throughout this disk. We determine exactly which disk points can attain zero, and give a quantitative restriction on the Weyl support of every product attaining them. [Collective-factor theorem and the two charge polygons](collective-product.md)

| Line | All weights at which a residual product attains zero |
|---|---|
| Through the neutral charge | Every permutation of $(4,1,1)/6$, and $(0,1,1)/2$ with zero on the neutral charge |
| Away from the neutral charge | Every permutation of $(4,1,1)/6$ |

## An exact gap on the other contact points

Write the four physical letters of a residual Weyl label $w=(u,v)\in\mathbb F_3^6$ as $(a_i,b_i)$, where $a=(u,-\sum u)$ and $b=(v,0)-(\sum v)\mathbf1$. At collective charge $(j,l)$ define $h_{j,l}(w)=(-1/2)^{m_{j,l}(w)}$ with $m_{j,l}(w)=\#\{i:a_i+j=b_i+l=0\}$. Here $l=0$ is an axial line and $l=1$ is the off-axis representative. Use the Weyl probability $s_w=|\operatorname{Tr}(W_w^*xy^*)|^2/27$. The energy for a normalized weight triple $p$ is $E(p,S)=\sum_{j,w}p_j h_{j,l}(w)s_w$.

The existing outer polygons have 22 and 24 edges. Each edge touches the disk at a point in its relative interior. To find that point, project $(1/3,1/3,1/3)$ orthogonally onto the edge line in $\mathbb R^3$. Its squared norm is exactly $1/2$ in all 46 cases. The axial symmetry exchanges the nonneutral coordinates, while the off-axis symmetry permits all permutations. The following representatives, written as integer ratios, each have $E(p,S)\ge1/4000$ uniformly in $x,y$.

| Line | Excluded contact ratios |
|---|---|
| Axial | $(1,0,1)$, $(1,4,9)$, $(1,16,25)$, $(1,64,81)$, $(1,256,289)$, $(4,1,9)$, $(16,1,9)$, $(16,9,49)$, $(16,25,81)$ |
| Off-axis | $(0,1,1)$, $(1,9,16)$, $(4,9,25)$, $(144,169,625)$ |

The same certificate gives the following stronger estimate at every surviving contact. For the axial $(0,1,1)$ contact let $T=\{(u,0):u\in\mathbb F_3^3\}$. At a heavy contact let $k$ denote the position of the 4 and set $T=\{w:m_{k,l}(w)\ge1\}$. Then
$$
 E(p,S)\ \ge\ \frac1{4000}\sum_{w\notin T}s_w.
$$
In the order axial $(0,1,1)$, axial $(1,1,4)$, axial $(4,1,1)$, and off-axis $(1,1,4)$, the four sets $T$ contain 27, 274, 273 and 274 labels. The explicit rays prove necessity of the support condition on the original product, even though the calculation uses orbit averages.

To see why, first Bell-dephase the residual product. The resulting separable state has probabilities $s_w$. Average over the same finite group that preserves all three charge energies, giving equal probabilities within each orbit $O$. The replay checks, on every orbit,
$$
 \frac1{|O|}\sum_{w\in O}\left(\sum_j p_j h_{j,l}(w)-\sum_a\lambda_a R_a(w)\right)
 \ \ge\ \frac{\mathbf 1_{O\cap T=\varnothing}}{4000},
 \qquad \lambda_a\ge0 .
$$
For each excluded contact take $T=\varnothing$. Each $R_a$ comes from a previously verified partial-transpose, projected Choi or projected realignment witness, with an allowed charge-preserving or charge-permuting symmetry applied to the witness. These transformations preserve residual separability, so every averaged witness has nonnegative expectation. Summing the displayed inequality with the original orbit masses proves the claim because $T$ is orbit-invariant. For a fixed $S$, an affine functional nonnegative on the polygon can vanish at an interior point only if it vanishes identically. The strict bound at an excluded contact rules this out. Consequently every possible disk zero lies among the four surviving contact representatives and their images. [Original scalar witness constructions](collective-product.md#three-valid-tests-on-the-residual-state) · [New rational multipliers](../../checks/four-copy-werner/charge-polygons/contact_weights.json)

## Attainment and the support of a zero

Write $|+\rangle=3^{-1/2}\sum_{j=0}^2|j\rangle$. At the flat axial $(0,1,1)$ contact, zero requires the operator $xy^*$ to belong to the span of translations $X^u$. They are diagonal in their joint Fourier basis, with distinct joint eigencharacters. A diagonal rank-one matrix is a scalar multiple of a projection onto one basis vector. Conversely, every such Fourier projection has uniform Weyl mass on $T$ and yields the unweighted charge profile $(3/16,0,0)$. This classifies all products in this case up to scalar.

For the three heavy representatives take $y=|+,+,0\rangle$ and $x=W_{u,v}y$ as in the table. At zero shift, $yy^*$ has uniform Bell mass on $(a,b,0;0,0,c)$ for $a,b,c\in\mathbb F_3$. Left multiplication by a Weyl translates this support. Substitution into the three charge weights gives the reported profiles, each of which has zero dot product with the indicated contact.

| Line and weights | Shift $(u;v)$ | Three charge expectations |
|---|---|---|
| Axial $(1,1,4)$ | $(0,0,1;0,0,0)$ | $(3/4,3/4,-3/8)$ |
| Axial $(4,1,1)$ | $(0,0,0;0,0,0)$ | $(-5/16,5/8,5/8)$ |
| Off-axis $(1,1,4)$ | $(0,0,1;0,1,0)$ | $(7/12,7/12,-7/24)$ |

For any product attaining a heavy contact, the support restriction puts $W_{k,l}\otimes xy^*$, in physical coordinates, in the span of Weyl strings with an identity in at least one position. Thus it belongs to the kernel of the fourfold projection onto traceless operators. Its rank is exactly three. The rank-three rigidity theorem gives $I_i\otimes R$ at some physical site with $R$ of rank one on the other three. This conclusion covers all heavy zeros, including residual vectors with no stabilizer assumption. [Low-rank kernel theorem](low-rank-kernel.md)

## Reproduction

From the repository root run

```sh
python3 checks/four-copy-werner/charge-polygons/verify_contact_weights.py
```

The standard-library checker recomputes all 46 contact points, reuses the two published lists of rays, replays the four support penalties and every strict lower bound over the rationals, and verifies the explicit product profiles. Each row of the certificate identifies the original vertex and ray, the group action, and the new nonnegative multiplier. The floating-point linear programs used to select combinations are unnecessary for replay. [Exact checker](../../checks/four-copy-werner/charge-polygons/verify_contact_weights.py)
