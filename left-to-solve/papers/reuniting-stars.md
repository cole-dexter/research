# Reuniting the stars in finitely many trips

Cole Dexter (@cole-dexter) and GPT-6 via Codex are co-authors and owners of this note, its computations and its Lean proofs.

The [lower bound](../proofs/mo-402126-lower.lean) in the planar regular case is verified in Lean using the definitions of [PR 181666](https://github.com/lefttosolve2/open-math-agents/pull/181666). The [operator and schedule lemmas](../proofs/mo-402126-filters.lean) and [initial position lemmas](../proofs/mo-402126-offsets.lean) support the upper bound. The passage from these lemmas to a complete physical schedule is written mathematics.

Eric's [original puzzle](https://puzzling.stackexchange.com/questions/111335/reunite-the-stars) and [MathOverflow 402126](https://mathoverflow.net/questions/402126) ask how fast a Guardian must move to reunite four stars escaping in the cardinal directions at unit speed. The Guardian can carry at most one star at a time. Each released star resumes its own original velocity. Following [Roland Bacher’s clarification](https://mathoverflow.net/questions/402126#comment1028147_402126), take the stars to be already separated when the Guardian sets out. In the symmetric problem take their initial positions to be their unit velocity vectors. Scaling gives any common positive radius.

**Theorem.** For every $N\ge2$, arbitrary initial positions and arbitrary fixed unit velocities, every Guardian speed $g>N-1$ suffices. Only finitely many trips are needed. If the velocities sum to zero and each star starts at its own velocity vector, no speed $g\le N-1$ suffices.

In particular the four-star answer is an unattained infimum of $3$. The first generalization has infimum $N-1$, and the second has an affirmative answer. The proof works in every finite-dimensional Euclidean space.

The dot product lower bound and the idea of cyclically carrying one star all the way to the next occur in [loopy walt's Puzzling answer](https://puzzling.stackexchange.com/a/111346), cited in [domotorp’s comment](https://mathoverflow.net/questions/402126#comment1038144_402126). The answer presents simulations for the upper bound, which the author [describes as empirical](https://puzzling.stackexchange.com/questions/111335/reunite-the-stars#comment314305_111346). We prove the upper bound by prescribing all travel times in advance.

For the lower bound put $v_i$ for star $i$'s free velocity and $p_i$ for its position. The sum $\sum_i v_i\cdot p_i$ starts at $N$, must end at zero and has derivative at least $N-1-g$ almost everywhere. This proves the claim even for absolutely continuous motion with infinitely many switches.

## A system of linear equations

Write $L=N-1$ and extend the labels $v_i$ periodically with period $N$ to all integer indices. During step $n$ the Guardian carries star $n$ to the next star. Write $\delta_n$ for the duration and $w_n$ for the displacement. The speed condition is $|w_n|\le g\delta_n$. Any such trip can be made at constant speed $g$, by an out-and-back adjustment along a straight line while retaining the same cargo.

First construct a finite schedule from coincidence back to coincidence, with strict slack in every nonzero step. We want both sequences supported in $0,\ldots,M-1$, with $\delta_n>0$ throughout that range. The equations are
$$
\sum_{j=0}^{L-1}w_{n+j}
= v_{n-1}\sum_{j=0}^{L-1}\delta_{n+j}
\qquad(n\in\mathbb Z). \tag{1}
$$
Indeed the star just released at contact $n$ next meets the Guardian at contact $n+L$. Extending the Guardian's position and elapsed time constantly outside the schedule, equations with $n\le0$ give all initial pickups and those with $n+L\ge M$ give final coincidence.

Let $S$ denote forward shift and put
$$
H(X)=\sum_{j=0}^{L-1}X^j,\quad G(X)=H(X^N),\quad C(X)=G(X)/H(X),\quad m=N(L-1).
$$
Here $C$ is a polynomial, since $X^N\equiv X$ modulo $H$. For any finitely supported nonnegative scalar sequence $\eta$, define
$$
\delta=G(S)\eta,\qquad w=C(S)\bigl(v_{n-1}(H(S)\eta)_n\bigr)_{n\in\mathbb Z}. \tag{2}
$$
Multiplication by the periodic $v_{n-1}$ commutes with $G(S)$, so $H(S)w=G(S)(v_{n-1}(H(S)\eta)_n)_n=(v_{n-1}(H(S)\delta)_n)_n$, proving (1). Each output at $n$ depends only on inputs $n$ through $n+m$.

## Geometric inputs

We first design positive periodic weights for inputs of the form $\eta_n=r^n d_n$ with $r>0$ and $d$ periodic of period $N$. Write $P$ for the cyclic shift $(Pa)_i=a_{i+1}$ on scalar or vector-valued arrays of length $N$, with $\|a\|_2^2=\sum_i |a_i|^2$. We claim
$$
\frac{H(r)}{L}\|a\|_2\le\|H(rP)a\|_2\le H(r)\|a\|_2. \tag{3}
$$
The upper bound is the triangle inequality. To prove the lower bound for $r\ne1$, put $a=(I-rP)b$, possible since $P^N=I$. Then $H(rP)a=(I-r^L P^{-1})b$. For nonzero $b$ the squared norm ratio is
$$
\frac{1+r^{2L}-2r^L u}{1+r^2-2ru},\qquad
u=\frac{\langle b,Pb\rangle}{\|b\|_2^2}\in[-1,1].
$$
After clearing the denominator the required inequality is affine in $u$. At $u=1$ the square root is $H(r)$, and at $u=-1$ it is $(1+r^L)/(1+r)\ge H(r)/L$. The last inequality follows by summing $r^j+r^{L-j}\le1+r^L$ for $1\le j<L$. Continuity covers $r=1$.

For (2) define the linear map $B_r$ by $w_n=r^n G(r)(B_r d)_n$. Durations are $r^n G(r)d_n$. By (1)
$$
(H(rP)B_r d)_i=v_{i-1}(H(rP)d)_i.
$$
Since $|v_i|=1$, (3) gives $\|B_r\|_{2\to2}\le L$. On putting $x=r/(1+r)$ the map extends continuously to $0\le x\le1$. Indeed its entries are quotients of polynomials of degree at most $m$ by $G(r)$, with nonzero denominator at zero and leading coefficient one. Write $B(x)$ for this extension.

For each $x$ choose the unique vector of weights satisfying
$$
d_i(x)=1+\frac{|(B(x)d(x))_i|}{g}.
$$
The right side defines a contraction with constant $L/g<1$. The weights are continuous in $x$ by uniform convergence of the iterations from zero and satisfy $d_i(x)\ge1$. They give strict slack for every geometric profile, including its normalized endpoint limits.

## From geometric inputs to a finite schedule

Choose a large integer $K>m$. Set
$$
x_n=\min(1,\max(0,1-(n-m+1)/K)),\quad
\phi_n=\prod_{k<n}x_k\prod_{k\ge n}(1-x_k),\quad
\eta_n=\phi_n d_n(x_n).
$$
Each product has only finitely many nonidentity factors. Precisely $m\le n<m+K$ give positive inputs. Thus $M=m+K$ and all durations on $[0,M)$ are positive, using just the first and last terms in $G$.

For $0\le n<M$ remove the common positive factor $\prod_{k<n}x_k\prod_{k\ge n+m}(1-x_k)$ from the inputs of the block in (2). The remaining entries are
$$
d_{n+j}(x_{n+j})\prod_{k=0}^{j-1}x_{n+k}\prod_{k=j}^{m-1}(1-x_{n+k}),\qquad 0\le j\le m.
$$
Uniformly over $n$ these approach the corresponding entries with every $x_{n+k}$ replaced by $x_n$, since $|x_{n+k}-x_n|\le m/K$ and the finitely many block maps are uniformly continuous on the compact cube. For a constant block parameter $x$ the slack $g\delta_n-|w_n|$ after normalization is exactly
$$
g\sum_{j=0}^{L-1}x^{jN}(1-x)^{m-jN}
$$
by the weight equation, with both endpoints included by continuity. This has a positive minimum. Therefore for all sufficiently large $K$, every step of the finite schedule has strict slack.

## Starting from separated stars

First arrange, at some positive time $t_0$, that every star is at $t_0v_i$ and the Guardian is with star zero. For arbitrary starts the Guardian can intercept each star, then carry it until placing it at $tv_i$ at some later time $t$. For a star still moving on $x_i+tv_i$, a Guardian at $Y$ at time $s$ can intercept it after duration $h$ whenever $(g-1)h\ge|x_i+sv_i-Y|$. The next trip to drop it at $(s+h+k)v_i$ is possible if $(g-1)k\ge|x_i|$. Both conditions hold for large durations since $g>1$. A released star stays on its prescribed trajectory. Finish by intercepting star zero. If all stars meet earlier we can stop then.

Write $T_n,P_n$ for cumulative time and position at contact $n$ in the ideal schedule, with $T_0=0$, $P_0=0$. Take $M$ sufficiently large, say $M>L^2+2L$. The real contacts are to be
$$
t_n=t_0+A T_n+b_n,\qquad Q_n=A P_n+E_n
$$
for a large scaling factor $A$. Set $b_0=0$ and
$$
b_{r+kL}=-\frac{t_0}{N}\max(L-k,0)\qquad(1\le r\le L,\ k\ge0).
$$
Put $E_0=t_0v_0$, $E_r=(t_0+b_r)v_r$ for $1\le r\le L$, and recursively
$$
E_{n+L}=E_n+(b_{n+L}-b_n)v_{n-1}\qquad(n\ge1).
$$
This guarantees all pickups, by (1) for the ideal schedule and the free motion of each released star. In particular $Q_r=t_r v_r$ for the first pickups. For $1\le r\le L$ we have $E_r=t_0v_r/N$. The next $L$ increments in this residue class each contribute $t_0v_{r-j}/N$ for $j=1,\ldots,L$, since $L\equiv-1$ modulo $N$. Thus for $k\ge L$
$$
b_{r+kL}=0,\qquad E_{r+kL}=\frac{t_0}{N}\sum_{i=0}^{N-1}v_i.
$$
Every final contact has the same position correction and zero time correction. Equation (1) for $M-L\le n\le M$ therefore guarantees that all stars meet at $Q_M$.

Finally for each of the finitely many steps,
$$
\frac{t_{n+1}-t_n}{A}\longrightarrow\delta_n>0,\qquad
\frac{Q_{n+1}-Q_n}{A}\longrightarrow w_n,\qquad |w_n|<g\delta_n.
$$
One sufficiently large finite $A$ makes every duration positive and every trip possible at speed $g$. This completes the construction.
