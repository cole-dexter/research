# The least total curvature of a closed plane curve of given length in a disk

Cole Dexter (@cole-dexter) and GPT-6 via Codex are co-authors and owners of this note, its computations and its Lean proofs.

The [Lean proof](../proofs/mo-361933-variation.lean) verifies the polygonal variation estimate in a real inner product space. The optimal bounds and the equality classification are written arguments. [Numerical checks](../computations/curvature.py) test polygons and approximations to the limiting constructions.

[Ivan Meir’s question on MathOverflow](https://mathoverflow.net/questions/361933) asks for the least total curvature of a smooth closed curve of prescribed length $2\pi<L<4\pi$ in the unit disk. We treat regular closed curves, allowing self-intersections and repeated traversals as in the question’s discussion of equality. Write $K=\int|\kappa|\,ds$ for total absolute curvature and $m$ for turning number. A continuous tangent angle changes by $2\pi m$ in one circuit.

## Answer

Let $q_*$ be the unique root in $(0,2\pi/3)$ of
$$
2\pi+2\tan(q_*/2)-q_*=4+2q_*,
$$
and put $L_*=4+2q_*\simeq6.46795277$. The infimum is
$$
\boxed{\displaystyle
\begin{cases}
2\pi+2q,\quad 2\pi+2\tan(q/2)-q=L,\quad 0<q<q_*,
   &2\pi<L<L_*,\\[2mm]
2\pi+L-4,&L_*\le L<2\pi+4,\\[2mm]
4\pi,&2\pi+4\le L<4\pi .
\end{cases}}
$$

* Below $2\pi+4$ there is **no smooth minimizer**. In the first regime the limiting construction replaces a circular arc with two sides of an inward triangle. In the second it joins two opposite arcs by crossing diameters.
* From $2\pi+4$ onward the minimizers are exactly the admissible curves of turning number $\pm2$ whose signed curvature has one weak sign. For example, traverse a circle of radius $L/(4\pi)$ twice.

The planar bound $L\le K$ goes back to I. Fáry, *Sur certaines inégalités géométriques*, Acta Sci. Math. Szeged 12 (1950), 117–124. G. D. Chakerian gives the space-curve inequality in [*An inequality for closed space curves*](https://projecteuclid.org/euclid.pjm/1103036705) (1962) and a short proof in [*On some geometric inequalities*](https://doi.org/10.2307/2034901) (1964). To determine the sharp value here we keep track of how the tangent direction retraces its angles.

## A length bound from tangent directions

We first prove bounds for a closed polygon in the unit disk whose successive edges are nonzero and never point in exactly opposite directions. Join consecutive directions by the shorter arcs on the direction circle. The resulting lifted tangent angle $\theta$ is constant along each edge and varies linearly through each turn, with the position held fixed during a turn. Its total variation is $K$.

Write $e(x)=(\cos x,\sin x)$ and $n(x)=(-\sin x,\cos x)$. Suppose we can assign a periodic vector $F$ along this circuit with
$$
F\cdot e(\theta)\ge1.
$$
Then $L\le\operatorname{Var}(F)$. Indeed, sample one value $F_i$ on each edge from vertex $x_i$ to $x_{i+1}$. Summation by parts gives
$$
L\le\sum_i F_i\cdot(x_{i+1}-x_i)
=\sum_i (F_{i-1}-F_i)\cdot x_i
\le\sum_i |F_{i-1}-F_i|\le\operatorname{Var}(F).
$$
We allow jumps of $F$, charged their full Euclidean length. The choices immediately before and after a jump will both be admissible at its angle.

### Turning number zero

The angle is periodic. Its range has width $D\ge\pi$, since directions in an open semicircle cannot close up. Rotate so the range is $[-\pi/2,h+\pi/2]$ with $h=D-\pi$. For $0\le x\le h$ set $F(x)=e(x)$. On either remaining end interval use
$$
F(x)=e(a)+\tan((x-a)/2)n(a),
$$
where $a=0$ on the left and $a=h$ on the right. Then $F(x)\cdot e(x)=1$. Its speed as a function of $x$ on the end intervals is $\tfrac12\sec^2((x-a)/2)\le1$, and the length of each end segment is one. Thus $|F'|\le1$ and $\int |F'|=h+2$ over the range.

Every intermediate angle is traversed at least twice. More explicitly, the two subpaths between a minimum and maximum each cross the full interval, so the integral of $1-|F'|$ against $|d\theta|$ is at least twice its integral over the range. Hence
$$
L\le\operatorname{Var}(F\circ\theta)\le K-2(D-h-2)=K-2\pi+4. \tag{1}
$$

### Turning number one

By reversal this also covers $m=-1$. Suppose $K\le4\pi$, so the total decrease of $\theta$ is
$$
Q=\frac{K-2\pi}{2}\le\pi.
$$
We prove
$$
L\le2\pi+g(Q),\qquad
g(d)=
\begin{cases}
2\tan(d/2)-d,&0\le d\le2\pi/3,\\
2d-2\pi+4\sin(d/2),&2\pi/3\le d\le\pi .
\end{cases} \tag{2}
$$

**Decomposing the angle path.** The decreasing pieces cover at most $Q$ radians modulo $2\pi$. Choose a direction outside their union, avoiding the finitely many edge directions. It is crossed once, positively, because the turning number is one. Cut there and set this angle to zero. The lift now runs from $0$ to $2\pi$ and remains between those values.

By a drop we mean a decrease $\theta(s)-\theta(t)>0$ between two times $s<t$, with no restriction on intermediate oscillations. We first explain how to organize a path having no drop larger than $2\pi/3$.

Mark the intervals of time on which the angle decreases, leaving nondecreasing stretches between them. Each marked block has an angle range $[a,b]$, attains $b$ before $a$, and hence consumes at least $b-a$ of the total decrease. After merging, its starting and ending angles need only lie in $[a,b]$.

Whenever consecutive blocks have ranges $[a,b]$ and $[c,d]$ with $a>c$ or $b>d$, merge them including the stretch between. The resulting block still attains its maximum before its minimum. Indeed, if one range contains the other, the containing block already did so. Otherwise the maximum is in the first block and the minimum in the second. The intervening stretch is nondecreasing and adds no new extrema. Since each merge removes a block, we arrive at a list with both endpoints nondecreasing. Its widths $d_i$ are at most the largest drop and satisfy $\sum_i d_i\le Q$.

**Assigning the vectors.** For an angle interval $[a,b]$ of width $w=b-a<\pi$, let $C(a,b)$ be the intersection of the tangents to the unit circle at its endpoints. In formulas,
$$
C(a,b)=e(a)+\tan(w/2)n(a)=e(b)-\tan(w/2)n(b).
$$
Use $C(a,a)=e(a)$. Throughout $[a,b]$ its dot product with $e(\theta)$ is at least one, since it points along the bisector and has length $\sec(w/2)$. Assign this constant vector to the block. Add degenerate endpoint blocks $[0,0]$ and $[2\pi,2\pi]$, which give the same vector.

The cost in variation to connect consecutive blocks with ranges $[a,b]$ and $[c,d]$, where $a\le c$ and $b\le d$, is at most
$$
\tan((b-a)/2)+(c-b)+\tan((d-c)/2). \tag{3}
$$
If $b\le c$, keep the first vector until the angle reaches $b$, jump to $e(b)$, follow $e(\theta)$ up to $c$ and jump to the second vector. If $c<b$, switch directly when the angle is in the overlap. Such a time exists since the intervening nondecreasing stretch starts at some value in $[a,b]$ and ends in $[c,d]$. Estimate the jump by passing through the auxiliary point $C(c,b)$. The two distances lie along the tangents at $b$ and $c$, and their sum is
$$
\tan((b-a)/2)+\tan((d-c)/2)-2\tan((b-c)/2),
$$
which is at most (3). A switch at a single shared endpoint of time intervals is harmless, since both vectors are admissible there.

Summing (3), the signed gaps $c-b$ telescope to $2\pi-\sum_i d_i$. Every tangent leg appears twice per block. Hence $L\le2\pi+\sum_i g(d_i)$ when there is no drop exceeding $2\pi/3$.

**A large drop.** If there is a larger drop, choose a maximum one, from $\beta=\theta(s)$ down to $\alpha=\theta(t)$, $s<t$, with $d=\beta-\alpha>2\pi/3$. Then $d\le Q\le\pi$. Before $s$ the angle is at most $\beta$, after $t$ it is at least $\alpha$, and between these times it stays in $[\alpha,\beta]$, all by maximality. The total increase between $s$ and $t$ is at most $Q-d$.

Put $p=3d/2-\pi$, so $0<p\le d/2$, and assign the two vectors
$$
X=C(\alpha+p,\beta),\qquad Y=C(\alpha,\beta-p).
$$
Use $X$ from $s$ until the first time the angle reaches $\alpha+p$, then $Y$ up to $t$. After that switch the angle cannot rise above $\alpha+p+Q-d\le\beta-p$, since $d-2p=2(\pi-d)$. Thus the two assignments are admissible throughout, even when $d=\pi$.

On the path before $s$ and the path after $t$, perform the previous block construction separately. Their total decrease is at most $Q-d<\pi/3$. To connect the left list to $X$, absorb into $X$ the terminal blocks whose lower endpoints exceed $\alpha+p$. Those blocks and their connecting stretches lie entirely in $[\alpha+p,\beta]$ because all earlier values are at most $\beta$. In the same way absorb into $Y$ the initial blocks of the right list whose upper endpoints are below $\beta-p$. Formula (3) now applies to every connection except $X$ to $Y$. The retained ordinary blocks still have total width at most $Q-d$.

In the sum of the signed gaps, the large drop contributes $-(\beta-p)+(\alpha+p)=-d+2p$ in place of the usual $-d$. There is one outer tangent leg at each of $X,Y$, of length
$$
v=\tan((d-p)/2)=\cot(d/4).
$$
In coordinates with the bisector horizontal these points have the same first coordinate and opposite second coordinates, giving
$$
|X-Y|=2\sin(d/2)-2v\cos(d/2).
$$
The right side is nonnegative since $d\ge2\pi/3$. Thus the excess cost over the base $2\pi$ contributed by this drop is
$$
-d+2p+2v+|X-Y|=2d-2\pi+4\sin(d/2)=g(d).
$$
Again we obtain $L\le2\pi+\sum_i g(d_i)$, counting the large drop once.

**Combining the widths.** The increasing function $g$ is superadditive for nonnegative arguments with sum at most $\pi$. On $[0,2\pi/3]$ this follows from convexity and $g(0)=0$. If two arguments in this interval have larger sum, convexity at fixed sum lets us move one to $2\pi/3$ and the other to the remaining amount in $[0,\pi/3]$, without reducing the sum of the two function values. On $[2\pi/3,\pi]$ the derivative is at least $2$, whereas on $[0,\pi/3]$ it is at most $1/3$. Hence moving the remaining amount into the larger argument increases the value. This last comparison also covers a pair with one argument already larger than $2\pi/3$. Since $\sum_i d_i\le Q$, (2) follows.

## Smooth curves and strictness

Approximate a smooth regular curve by fine inscribed polygons. On each short subarc the lifted directions have oscillation less than $\pi/4$. The chord is the integral of the tangent, so its angle lies between the extreme angles of that subarc and is attained by the tangent there. Taking these samples in order, including the periodic continuation of the lift, shows that the polygon has the same turning number and total curvature no larger. Consecutive chord turns are smaller than $\pi$. The polygon lengths tend to $L$. Because the right sides of (1) and (2) are increasing, these bounds pass to smooth curves.

For the smooth curves in the question both bounds are strict whenever they apply. First there is an open interior subarc on which the curvature is nonzero. Otherwise every component off the boundary would be straight. A straight segment in the disk cannot meet the boundary tangentially, as would be required at an endpoint of such a component. A closed regular curve cannot be straight everywhere. The remaining possibility, a curve carried by the boundary, has length a multiple of $2\pi$.

On a shorter interior subarc with signed curvature of fixed strict sign, perturb the curve by a small positive multiple of $\phi v$, where $\phi$ is a nonzero nonnegative smooth bump and $v$ is a fixed vector opposing the curvature vector throughout its support. The first variation of length in arclength coordinates is $-\int\phi\,\gamma''\cdot v\,ds>0$. Both the disk constraint and regularity persist. The signed turning of this subarc is unchanged since the endpoint tangents are fixed and the perturbation is small. Its curvature keeps the same sign, so its absolute turning is unchanged as well. Thus one can increase $L$ without changing $m$ or $K$, which proves strictness.

## Sharpness and inversion

For $2\pi\le K\le4\pi$ write $q=(K-2\pi)/2$. Curves with $K<2\pi$ are excluded by the turning number when it is nonzero, and for turning number zero by the range condition $D\ge\pi$. For $K<4\pi$ the only possible turning numbers are $0,\pm1$. The greater of (1) and (2) is
$$
B(q)=\begin{cases}
2\pi+2\tan(q/2)-q,&0\le q\le q_*,\\
4+2q,&q_*\le q\le\pi.
\end{cases}
$$
Indeed, on $[0,2\pi/3]$ their difference in the order (2) minus (1) is convex, positive at zero and negative at $2\pi/3$, so it has just one zero there. Beyond $2\pi/3$ use $4\sin(q/2)\le4$. Both pieces of $B$ increase strictly.

Two piecewise smooth constructions attain this envelope for $0<q<\pi$.

* For $0<q\le q_*$ put $\alpha=q/2$, $A=e(-\alpha)$ and $B_1=e(\alpha)$. Travel counterclockwise along the long circular arc from $B_1$ to $A$, then from $A$ through
  $$
  C=(\cos\alpha-\sin\alpha\tan\alpha,0)
  $$
  to $B_1$ along straight segments. Since $\alpha<\pi/3$, the point $C$ is in the disk. Both segments have length $\tan\alpha$. The turns at $A,C,B_1$ are $q,-q,q$ respectively. The length is $2\pi-q+2\tan(q/2)$ and the total curvature is $2\pi+2q$.
* For $q_*\le q<\pi$ take the same endpoints with $\alpha=q/2$. Follow the short counterclockwise arc from $A$ to $B_1$, the diameter to $-B_1$, the short clockwise arc to $-A$, and the diameter to $A$. Each corner turns through $\pi/2$ in absolute value. This gives length $4+2q$ and total curvature $2\pi+2q$.

The separate bound (2) also has limiting examples where the second construction gives a longer curve. The first construction works up to $q=2\pi/3$. For $2\pi/3<q<\pi$ put $\alpha=\pi-q$ and instead take $C=(-1,0)$ in that construction. The long arc has length $2q$, the two segments each have length $2\sin(q/2)$, and the three signed turns are $\pi-q/2,-q,\pi-q/2$. This gives the second expression in (2).

For $2\pi<L<2\pi+4$ take $q$ with $B(q)=L$, then let $q'$ decrease to $q$ from above. The constructions for $q'$ have length strictly larger than $L$. Subdivide the circular arcs into short chords, so the resulting polygon still has length greater than $L$ and total turning arbitrarily close to $2\pi+2q'$. Smooth its periodic unit-speed parametrization by convolution with a nonnegative smooth kernel of small support and integral one. The smoothed curve stays in the convex disk and its length tends to the polygonal length. At any corner only the two adjacent velocities enter, because the support is short. The velocity passes monotonically along the segment joining them, never vanishes, and turns through the original signed angle. Hence the absolute turning is preserved. A final homothety about the origin reduces the length to exactly $L$ and preserves total curvature. This proves the infimum, and strictness rules out attainment.

Finally, if $2\pi+4\le L<4\pi$, (1), (2) and strictness exclude all curves of turning number $0,\pm1$ with $K\le4\pi$. The inequality $K\ge2\pi |m|$ now gives the lower bound $4\pi$ and forces $|m|=2$ and curvature of one weak sign in case of equality. The converse is immediate, and the twice-traversed circle realizes the prescribed length.
