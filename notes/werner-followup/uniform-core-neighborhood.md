# A uniform neighborhood of the product cores through the four-copy endpoint

Cole Dexter and GPT 6.2 Astra · [Product-core chart and spectral gap](core-chart.md)

Use the conventions of the core-chart note, with $P_0=P\otimes p^{\otimes3}$, $L_t=R_t^{\otimes4}-g(t)I$ and $g(t)=(1-2t)(1-t)^3$. On the set of unit rank-at-most-two matrices within normalized Frobenius distance $31/1000$ of the normalized product-core family, $q_t(C)\ge g(t)$ for all $0<t\le1/2$. The equality cases for $t<1/2$ are the normalized cores. At $t=1/2$ the equality cases in this tube are the matrices in the tube of the form $P'\otimes xy^*$ up to site permutation, where $P'$ is a scalar rank-two orthogonal projector and $x,y$ may be distinct, entangled three-site vectors.

Mishra and Senthilkumar computed the endpoint second variation at a projector times an arbitrary rank-one tail under the lower-copy endpoint hypothesis. Tomar’s Theorem 5.2 gives qualitative endpoint neighborhoods around product planes under that same hypothesis, which holds at three copies. The calculation here gives a uniform numerical radius at four qutrit copies, a sharp interior bound and the equality cases inside that radius. [Mishra and Senthilkumar, contraction notes, Proposition 4](https://github.com/anshM123/werner-npt-research/blob/cdbaf899902c0541e652c70451ea8f355e5208be/contraction-notes/NOTES.md#L89-L119) · [Tomar, Theorem 5.2](https://www.mefyi.com/papers/werner-endpoint-inequality/)

Use the nearest scaled core as in the preceding argument. Work in its unnormalized rank-two chart $C(Y)=P_0+Y+Z(Y)$ with $Z=DNB$, $N=(I+A)^{-1}$, and with $Y$ orthogonal to all core-orbit and scaling directions. The active-site group $K=\mathrm U(2)\times\mathrm U(1)$ acts by conjugation, commutes with the physical map, preserves the rank chart, and preserves the core tangent subspace. Let $Y_s$ be its orthogonal invariant projection (Haar average) and $H=Y-Y_s$. Scalar $A$ is excluded by orthogonality to complex scaling. The invariant parts of $B,D$ are precisely scalar $2\times2$ matrices for each nonzero spectator word, with no outside-active entries. Thus $C(Y_s)=P\otimes xy^*$ for possibly different three-site vectors $x,y$. Its objective is nonnegative, since $q_t(P)=2(1-2t)$ and the rank-one tail minimum is at least $(1-t)^3$ by partial transpose and $I-tF\succeq (1-t)I$. For $0<t<1/2$, equality in the tail requires its pure product across the two global parties to lie in the symmetric sector at every site. The single-site swap then has expectation $\operatorname{Tr}(\rho_i^x\rho_i^y)=1$ after normalization, forcing the two one-site marginals to be the same pure state at every site. Hence $x$ and $y$ must be proportional copies of one product vector. At $t=1/2$ every such invariant-chart point has zero objective.

The derivative of the gap at $Y_s$ in direction $H$ is zero because it is invariant under $K$ and the Haar mean of $H$ is zero. It remains to prove strictly positive second derivative along $Y_s+vH$, $0\le v\le1$, if $H\ne0$. Its norm is at most $y=\|Y\|_2$. Normalize the direction to $h=H/\|H\|_2$. It belongs to the complement of the invariant part and to the normal complement of the orbit tangent directions. At the origin its quadratic coefficient is at least $r(t)=2t(1-t)^3$. To see this directly in the preceding eigenvalue table, eliminate the entire scalar sector; the zero-spectator active plane motions already lie perpendicular to $h$. The nonzero eigenvalues in this block are at least $r(t)$. At all other spectator words the traceless bound is at least $2tb$, and the outside-active bound at least $tb(3-4t)\ge 2tb(1-t)$, where $b=(1-t)^{3-k}$. They are both at least $r(t)$ even at $t=1/2$.

Put $u=y/(1-y)$, $w=1+u$, $z'=u+u^2/2$, and let $W=1-m(t)$ be the positive width of the physical spectrum. Each norm below without subscript is Frobenius, except the inverse bound $\|N\|_{\rm op}\le w$. The identity
$$Z'=D_hNB+DN B_h-DNA_hNB$$
gives $\|Z'\|\le z'$ by Cauchy–Schwarz and $\|D\|\|B\|\le y^2/2$. Differentiating once more yields
$$
Z''=2(D_h-DN A_h)N(B_h-A_hNB).
$$
Its trace norm is at most $w(1+u^2)$. Indeed $2\|D_h-DN A_h\|\|B_h-A_hNB\|$ is bounded by the sum of the squared norms, which is at most $(\sqrt{\|D_h\|^2+\|B_h\|^2}+u\|A_h\|)^2\le1+u^2$. Moreover
$$
\|Z''-2D_hB_h\|_1\le u+wu+wu^2.
$$
Expanding the last derivative gives respectively an inverse-difference term bounded by $2u\|D_h\|\|B_h\|$, two mixed terms bounded together by $2w^2y\|A_h\|\sqrt{\|D_h\|^2+\|B_h\|^2}$, and a last term bounded by $2w^3\|D\|\|B\|\|A_h\|^2$. These yield the displayed estimate.

Half the second derivative in direction $h$ is
$$
\langle h+Z',L_t(h+Z')\rangle+
\operatorname{Re}\langle L_t(P_0+Y+Z),Z''\rangle ,
$$
where $Y$ here denotes the current segment point. The core value uses $Z'=0$, $Z''=2D_hB_h$. Because every bottom corner is orthogonal to the upper and side blocks, centering the spectral interval bounds the two off-diagonal terms involving $h$ and $Y$ by $W\|Z'\|$ and $(W/2)y\|Z''\|$ respectively. Also $\|L_t\|_{\rm op}\le W$ on Hilbert–Schmidt space and $\|L_tP_0\|_{\rm op}=r(t)$ on the physical-word space. Together with $\|Z\|\le yu/2$, the possible loss from the core Hessian is at most
$$
W\big[z'+(z')^2+uw(1+u^2)/2\big]+r(t)(u+wu+wu^2).
$$
Here $y(1+u)=u$.

One has $W/r(t)\le12$ on $0<t\le1/2$. For $1/3\le t\le1/2$ this ratio is $3/[2(1-t)^3]\le12$. For $0<t\le1/3$, the stronger bound $W/r(t)\le6$ follows because $12t(1-t)^3-[1-(1-3t)^4]=3t^2(6-24t+23t^2)\ge0$ on that interval. The normalized radius $31/1000$ implies $u\le23/500$ by the squared distance formula. Consequently the last loss bound divided by $r(t)$ is at most $61056605069/62500000000<1$. This proves strict convexity along the segment. Equality requires $H=0$, and the invariant-point computation gives the stated cases.

The rational check gives additional radii of $17/500$ through $t=12/25$, $9/250$ through $47/100$, $3/80$ through $23/50$ and $39/1000$ through $9/20$. The larger radius at a smaller endpoint uses the corresponding upper bound on $W/r(t)$. [Exact radius checker](../../checks/four-copy-werner/core-chart/uniform_radius.py) · [Replay instructions](../../checks/four-copy-werner/core-chart/README.md)
