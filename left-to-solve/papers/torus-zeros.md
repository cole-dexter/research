# How far apart can two zeros of a normalized elliptic function be?

Cole Dexter (@cole-dexter) and GPT-6 via Codex are co-authors and owners of this note, its computations and its Lean proofs.

The [Lean file](../proofs/mo-222846-quadratic.lean) verifies the sharp quadratic length bound, including equality and the exit estimate for continuously differentiable paths. The torus argument and integral estimates are written proofs.

[Fougeroc’s question](https://mathoverflow.net/questions/222846) asks how separation of the zeros controls the derivative, the integral of the reciprocal and the area on which a function is small. The [author’s follow-up](https://mathoverflow.net/a/223908) fixes the two poles and measures length by integrating the modulus of the function along the path. These choices matter. The optimal derivative bound has exponent $1/3$ for that length and exponent $1$ for ordinary distance. With moving poles, even fixed, distinct zeros can coexist with convergence to zero almost everywhere.

## The fixed-pole problem

Use the flat length $|dz|$ and area $dA$ on $T=\mathbb C/\Lambda$. Fix distinct $P_1,P_2\in T$. Consider nonconstant meromorphic $f$ with at most simple poles at those two points, no other poles, only simple zeros, and $\int_T|f|\,dA=1$. It has exactly two zeros, say $z_-,z_+$. Define
$$
\delta(f)=\inf_{\gamma:z_-\to z_+}\int_\gamma |f(z)|\,|dz|,
\qquad D(f)=\min_{\pm}|f'(z_\pm)|.
$$
Use rectifiable paths avoiding the poles. A path reaching a simple pole has infinite weighted length. Constants have no zeros and are excluded from the derivative question. This also avoids relying on compactness of a family with the constants removed.

For each of the four solutions $b$ of $2b=P_1+P_2$ on $T$, put
$$
G_b(z)=\frac{1}{\wp_\Lambda(z-b)-\wp_\Lambda(P_1-b)},\qquad
k_b=\left(\int_T|G_b|\,dA\right)^{-1},\qquad k=\min_b k_b.
$$
These are explicit, strictly positive constants for the given torus and poles. The normalized function $k_b G_b$ has a double zero at $b$ with second derivative $2k_b$.

Write $M(\epsilon)$ for the infimum of $D(f)$ and $I(\epsilon)$ for the supremum of $\int_T |1/f|\,dA$, both under $\delta(f)\ge\epsilon$. As $\epsilon\downarrow0$,
$$
\boxed{\displaystyle
M(\epsilon)=(6k^2\epsilon)^{1/3}(1+O(\epsilon^{2/3})),
\qquad
I(\epsilon)=\frac{2\pi}{3k}\log\frac1\epsilon+O(1).} \tag{1}
$$
Both are finite and $M(\epsilon)>0$ for every positive $\epsilon$ for which the class is nonempty.

For the same class let $A(\epsilon,u)$ be the supremum of the area of $\{|f|\le u\}$. Define
$$
\Psi(s)=\frac12\int_{|v-s|\le1}\frac{dA(v)}{|v|}\qquad(s\ge0).
$$
The sharp joint asymptotic, along every sequence with $\epsilon,u\downarrow0$, is
$$
\boxed{\displaystyle
A(\epsilon,u)\sim \frac{u}{k}\,
\Psi\left((3/4)^{2/3} k^{1/3}\frac{\epsilon^{2/3}}{u}\right).} \tag{2}
$$
In particular the answer is asymptotic to $\pi u/k$ when $u/\epsilon^{2/3}\to\infty$, and to $2\pi u^2/(6k^2\epsilon)^{2/3}$ when $u/\epsilon^{2/3}\to0$. For fixed admissible $\epsilon>0$ one has $A(\epsilon,u)\sim 2\pi u^2/M(\epsilon)^2$ as $u\downarrow0$.

## Reduction to a quadratic zero

We use the standard even elliptic function $\wp_\Lambda$, with a single double pole on the torus and expansion $\wp_\Lambda(v)=v^{-2}+O(v^2)$ at the origin. See [DLMF §23.2](https://dlmf.nist.gov/23.2) and [§23.9](https://dlmf.nist.gov/23.9). By the argument principle on a translated period parallelogram, a nonconstant elliptic function takes each finite value as often as its total pole order, with multiplicity. In particular $\wp$ has degree two. Its evenness shows that a non-half-period $v$ and $-v$ are the entire fiber of $\wp(v)$, with both points simple. Here $P_1-b$ is such a point because $P_1\ne P_2$.

Consequently $G_b$ has exactly the indicated simple poles and $G_b(b+v)=v^2+O(v^4)$. Every allowed nonconstant function is a scalar multiple of $G_b-a$ for some complex $a$. Indeed, subtract a multiple of $G_b$ to cancel the pole at $P_1$. The residue theorem rules out a lone simple pole at $P_2$, and the remaining holomorphic function is constant. Hence both poles are present. Up to a constant phase the normalized functions are
$$
f_a=\frac{G_b-a}{L_b(a)},\qquad L_b(a)=\int_T|G_b-a|\,dA .
$$
The function $L_b$ is positive and Lipschitz, with Lipschitz constant at most the area of $T$.

All $G_b$ are invariant under $z\mapsto P_1+P_2-z$. Their fibers therefore consist of a pair of reflected points, or a double point at a fixed point of the reflection. There are just four double fibers, with different values since the degree is two. The moduli of the derivatives at the two simple zeros agree. To study a collision at any $b$, use the corresponding $G_b$, so that the colliding value is zero.

Near $b$ take a complex coordinate $w$ in which $G_b=w^2$ and write $z=b+h(w)$. Indeed the analytic square root of $G_b(b+v)/v^2$ with value $1$ at zero is even. Multiplying it by $v$ gives an odd coordinate with derivative $1$, whose inverse satisfies $h'(w)=1+O(|w|^2)$. Write $a=t^2$, $r=|t|$, and $\lambda=1/L_b(t^2)=k_b(1+O(r^2))$. Locally,
$$
f_a(b+h(w))=\lambda(w^2-t^2),\qquad
D(f_a)=2k_b r(1+O(r^2)). \tag{3}
$$

## Length and the reciprocal integral

The segment from $-t$ to $t$ in the $w$ coordinate has weighted length $\frac43 k_b r^3(1+O(r^2))$. To see that no distant shortcut changes the leading constant, use the primitive
$$
H(w)=w^3/3-t^2w.
$$
The integral of $|w^2-t^2|\,|dw|$ on any path is at least the absolute change in $H$. For paths inside $|w|\le3r$ this gives $4r^3/3$ between the zeros. On the first exit to $|w|=3r$, one has $|H(w)|\ge6r^3$ while $|H(-t)|=2r^3/3$. Applying the same bound to this initial part suffices for every path leaving the disk. On the whole disk the extra length factor $\lambda|h'|$ is $k_b(1+O(r^2))$. Thus
$$
\delta(f_a)=\tfrac43 k_b r^3(1+O(r^2)),
\qquad \frac{D(f_a)^3}{\delta(f_a)}\longrightarrow 6k_b^2. \tag{4}
$$

Outside a fixed small coordinate disk the integral of the reciprocal stays bounded. Inside, its density is $|h'(w)|^2/(\lambda|w^2-t^2|)$. In $|w|\le2r$ the substitution $w=t\xi$ gives a bounded contribution, since $|\xi^2-1|^{-1}$ has only integrable simple poles there. In $2r\le|w|\le R$ the density is
$$
\frac{1}{k_b |w|^2}
\left(1+O\left(|w|^2+\frac{r^2}{|w|^2}\right)\right).
$$
The errors have bounded integrals. We obtain
$$
\int_T|1/f_a|\,dA=\frac{2\pi}{k_b}\log\frac1r+O(1)
=\frac{2\pi}{3k_b}\log\frac1{\delta(f_a)}+O(1). \tag{5}
$$

## Uniformity away from collisions

Fix one generator $G=G_b$ for this paragraph. On a compact set of finite parameters $a$ avoiding the four branch values, the inverse function theorem gives uniform regular coordinates at the two zeros. More explicitly, near each parameter take two disjoint inverse branches of $G$ on a disk about that value. Shrink to the concentric half disk for the parameters, then use a finite cover. The derivative at either zero is uniformly bounded below, and integrating $1/|v-a|$ in these charts gives a uniform bound for the reciprocal integral. Changing variables from $z$ to $f_a(z)$ on the two branches gives
$$
\operatorname{area}\{|f_a|\le u\}
=\frac{2\pi u^2}{D(f_a)^2}+o(u^2) \tag{6}
$$
uniformly, since the area Jacobians of the inverse branches converge uniformly to their values at the centers.

The parameter at infinity needs a separate check. Let $B=\operatorname{area}(T)$. As $|a|\to\infty$, $L_b(a)=B|a|+O(1)$. The two zeros approach the two simple poles. Near either pole use $v=1/G$ and put $\alpha=1/a$. Then
$$
|f_a|=\frac{|a|}{L_b(a)}\frac{|v-\alpha|}{|v|}.
$$
At the zeros $D(f_a)$ grows comparably to $|a|$ since $|dv/dz|$ is bounded above and below near the poles. The reciprocal integral stays bounded by the local integrability of $1+|\alpha|/|v-\alpha|$ with a uniform integral on fixed disks. For small $u$, the sublevel condition forces $|v-\alpha|\le C u|\alpha|$, giving area $O(u^2/|a|^2)$. Outside the pole neighborhoods $|f_a|$ tends uniformly to $1/B$. This proves uniformity of (6) up to infinity in the additive $o(u^2)$ sense, by first taking $|a|$ large and then using the compact estimate.

By (4) the constraint $\delta\ge\epsilon$ rules out neighborhoods of all four collisions for fixed $\epsilon>0$. This proves the fixed-$\epsilon$ bounds, including the area formula by taking suprema in (6).

## Optimizing the estimates

Near a collision the condition $\delta\ge\epsilon$ implies
$$
r\ge r_b(\epsilon)(1-O(\epsilon^{2/3})),\qquad
r_b(\epsilon)=\left(\frac{3\epsilon}{4k_b}\right)^{1/3}.
$$
Indeed either $r\ge r_b(\epsilon)$ already or the error in (4) is $O(\epsilon^{2/3})$. Conversely taking $r=r_b(\epsilon)(1+C\epsilon^{2/3})$ with a sufficiently large fixed $C$ ensures admissibility. Equation (3) bounds $D$ below by $2k_b r(1-C' r^2)$, increasing on a sufficiently small interval. Together with (5) and the uniform estimates elsewhere this proves (1), with both sharp bounds approached at a branch minimizing $k_b$.

As $r,u\to0$ near one collision, the entire sublevel set lies in the coordinate chart and $|w|^2\le r^2+u/\lambda$. Its area Jacobian $|h'(w)|^2$ tends uniformly to one. Under $v=w^2$ the two sheets contribute a combined density $1/(2|v|)$. Rotating and scaling the disk $|v-t^2|\le u/\lambda$ thus gives
$$
\operatorname{area}\{|f_a|\le u\}
=(1+o(1))\frac{u}{\lambda}\Psi(\lambda r^2/u)
=(1+o(1))\frac{u}{k_b}\Psi(k_b r^2/u). \tag{7}
$$

Here $\Psi$ is positive and continuous by local integrability, and nonincreasing by writing $1/|v|$ as a superposition of indicators of centered disks. The area of intersection of two disks decreases with center separation, as seen by slicing parallel to the line of centers. Polar integration gives $\Psi(0)=\pi$ and $\Psi(s)\sim\pi/(2s)$ as $s\to\infty$. Consequently $\Psi((1+o(1))s)/\Psi(s)\to1$ for arbitrary varying $s\ge0$, by compactness on bounded intervals and the asymptotic on unbounded sequences. This justifies the last replacement in (7).

For each branch substitute the lower bound on $r$ in (7) to bound the area above. The argument of $\Psi$ becomes $(3/4)^{2/3} k_b^{1/3}\epsilon^{2/3}/u$ up to a relative error tending to zero. Both the prefactor and the profile favor the smallest $k_b$. Away from collisions the area is $O(u^2)$, negligible since the right side of (2) is comparable to $u^2/(u+\epsilon^{2/3})$. These estimates apply to every sequence by passing to a subsequence in the compactified parameter plane. The admissible choice of $r$ above at a minimizing branch attains the asymptotic, proving (2).

For ordinary flat zero separation at least $\eta$ and the same fixed poles, the identical reasoning uses $|h(t)-h(-t)|=2r(1+O(r^2))$. The three corresponding bounds as $\eta\downarrow0$ are
$$
M_{\rm flat}(\eta)\sim k\eta,\qquad
I_{\rm flat}(\eta)=\frac{2\pi}{k}\log\frac1\eta+O(1),\qquad
A_{\rm flat}(\eta,u)\sim\frac{u}{k}\Psi\left(\frac{k\eta^2}{4u}\right),
$$
where the last equivalence again assumes $u\downarrow0$.

## Moving poles and fixed ordinary separation

Fix $a\in T$ with $a\ne-a$ and take $p\to0$, $p\ne0$. Set
$$
J_p(z)=\frac{\wp(z)-\wp(a)}{1-\wp(z)/\wp(p)},\qquad
N_p=\int_T|J_p|\,dA,\qquad f_p=J_p/N_p .
$$
For small $p$ the zeros are precisely the two fixed simple zeros $\pm a$ and the simple poles are $\pm p$. The origin is removable. In the coordinate $v=1/\sqrt{\wp(z)}=z+O(z^5)$ near zero, with $\alpha=v(p)$, one has
$$
J_p=\frac{1-\wp(a)v^2}{v^2-\alpha^2}.
$$
The same inner disk and annulus calculation used for (5) gives $N_p=2\pi\log(1/|p|)+O(1)$. Outside the disk $J_p$ tends uniformly to $\wp(z)-\wp(a)$. Thus $f_p\to0$ locally uniformly off the origin, and for any fixed $u>0$ the sublevel area tends to the entire area of $T$. Moreover
$$
D(f_p)\sim\frac{|\wp'(a)|}{2\pi\log(1/|p|)},\qquad
\int_T|1/f_p|\,dA\sim
2\pi\log(1/|p|)\int_T\frac{dA}{|\wp(z)-\wp(a)|}.
$$
For the last assertion, $1/J_p$ converges in $L^1$ because its difference from $1/(\wp-\wp(a))$ is the fixed integrable function $-\wp/(\wp-\wp(a))$ divided by $\wp(p)$.

The ordinary distance between $\pm a$ is fixed and positive. A fixed joining path missing the origin has $f_p$-length tending to zero, so this example concerns ordinary separation and leaves the intrinsic constraint in the fixed-pole problem intact.
