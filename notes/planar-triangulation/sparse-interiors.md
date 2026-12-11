# Arbitrarily many occupied interior sites in a boundary-dominated summand

**Cole Dexter and GPT 6.2 Astra. Technical note, December 2, 2026.**

**Theorem.** Let A and B be finite noncollinear subsets of the real plane. Write I(S) for the number of occupied sites in the strict interior of the convex hull and τ(S)=|S|+I(S)−2. If k=I(B)≥3 and B has at least 79(k−1) occupied boundary sites, then
$$
\sqrt{\tau(A+B)}\ge\sqrt{\tau(A)}+\sqrt{\tau(B)}.
$$
There is no restriction on the cardinality, interior count or lattice rank of A. The proof controls a possible failure of a cardinality estimate near a specific growth budget by a separate sumset formed with the interior sites of B. The constant 79 is a sufficient value. The [complete planar proof](../../papers/planar-triangulation-inequality.md) treats arbitrary finite noncollinear summands.

Write p=k−1, m=|B|, t=τ(B)=m+p−1 and s=m−1=t−p. There are t−2p boundary sites of B, so the hypothesis is t≥81p. Put F(z)=1+z(z−t)/(2t). This polynomial increases for z≥s.

## Cardinality estimates at every test size

For any nonempty finite planar S, put q=|S|. For **every** budget g≥|S+B|−q,
$$
g\ge s,\qquad q\le F(g)+p/2,\qquad
q>F(g)\ \Longrightarrow\ |g-t|<\sqrt{tp}.\tag{1}
$$
Also
$$q\ge t/2\quad\Longrightarrow\quad g\ge 2t-2p-2.\tag{2}$$
The ordered sumset bound gives g≥s. It remains to prove the upper envelope and the additional estimate.

**Intrinsic rank two.** Translate B into its difference group, with 0∈B. Pack the finitely many occupied cosets of S far apart in the group, preserving both cardinalities. Choose a lattice basis. Let D be twice the lattice area of the hull of B, β its total lattice boundary count and J its total lattice interior count. Scott gives β≤2J+6, since J≥k≥3; hence Pick gives D≥2β−8≥2t−4p−8. Both D and 2m−5 are at least L=3t/2.

Use the general Laurent-layer estimate from the proof for [two occupied interior sites](two-interior-summand.md#applying-the-estimate-to-a-lattice-summand). Its proof applies to any m-site B and uses the general-hyperplane product estimate proved there. It gives positive layer masses u summing to q, in sequence, with nonnegative budgets totaling at most g. A layer of mass u costs at least min(D,m−3+min(u,m−2)), and the sum of all budgets strictly after that layer is at least u, including a terminal budget. Thus one can use the cheaper charge
$$c(u)=\min(L,t-p-2+u).$$
The budget of any nonempty tail is at least s, since even its first positive layer costs c(u) and requires another u. Any excess budget may be retained. [Schlesinger, *The Spectrum of Projective Curves*](https://math.berkeley.edu/publications/spectrum-projective-curves) · [Scott, Theorem, p. 396](https://doi.org/10.1017/S0004972700022826).

If there is just one layer of mass u and its cheaper charge is uncapped, then g≥t−p−2+2u and
$$2t(F(g)-u)\ge(g-t)^2-tp.$$
If its charge is capped, then writing η=L−t,
$$F(L+u)-u=F(\eta+u)+\eta\ge1-t/8+\eta>0.$$
This proves (1) for one layer. Suppose a first positive layer of mass u is followed by a nonempty tail of budget v≥max(u,s). By induction the latter has mass at most F(v)+p/2. We claim F(v+c(u))−F(v)≥u+p/2. If u≥2p+2, then c(u)≥t+p and the increase at that charge equals
$$v+p/2+pv/t+p^2/(2t).$$
If u≤2p+1, both c(u) and v are at least 3t/4, and the increase is at least 15t/32≥2p+1+p/2. Consequently every multilayer list actually satisfies q≤F(g), proving (1). If q≥t/2 then at least two positive layers give g≥2(m−2). A single positive layer gives g≥min(m−3+2q,L+q)≥2t−2p−2. This proves (2).

**Intrinsic rank at least three.** After coset packing, generically project the resulting integer lattice to dimension three so that all input points and sums remain distinct and three independent differences of B remain independent. This imposes finitely many proper polynomial exclusions on an integer matrix. The following estimates refer only to the cardinalities in that model. The planar interiors throughout the next section use the original sets.

Gardner–Gronchi Theorem 5.1 with fixed full-dimensional B gives, for q≤m−2, the lower bound g≥m+2q−3. Indeed the initial segment has q collinear sites, and its enlargement by the m-site long simplex has that growth. This is exactly the preceding uncapped inequality. For q≥m−2 put a=q/t, c=((m−3)/(6t))^(1/3). We have a≥5/6 and c≥1/2, so Theorem 6.6 gives
$$g/t\ge3ca^{2/3}+3c^2a^{1/3}+c^3\ge\sqrt{2a}+3/4\ge (1+\sqrt{1+8a})/2.$$
For the middle step, (3c)^6 a>8, and the last two terms are at least (3/4)(5/6)+1/8. For the final step square the nonnegative expressions using √(2a)≥3/8. Hence F(g)≥q. For (2), q between t/2 and m−2 satisfies it by the first bound. For q≥m−2 the minimum growth is nondecreasing in q: in a generic additive order, each additional point appended to the first m−2 sites creates a new largest sum. Thus the lower bound at m−2 is 3m−7≥2t−2p−2. [Gardner and Gronchi, Theorems 5.1 and 6.6](https://doi.org/10.1090/S0002-9947-01-02763-5).

## Using the interior translates of B

Set n=|A|, i=I(A), x=|A+B|−n and y=I(A+B)−i. Then x+y=τ(A+B)−τ(A). If i>0, (1) applies both at (n,x) and (i,y), since the interior sites of A plus B are interior to A+B. If A lies on two parallel lines the existing one-tight-summand theorem proves the conjecture, so suppose otherwise.

Let H consist of the k interior sites of B. If n>t/9 then n>9p and
$$ n\le i+y-3p.\tag{3}$$
Indeed A+H is in the interior. If H is collinear, A occupies at least three lines parallel to H and gains at least p sites on each by the one-dimensional sumset inequality. Otherwise pack the finitely many cosets of the difference group of H, and if necessary project generically to dimension two preserving the full dimension of H and the finite sums. Gardner–Gronchi Theorem 6.6 with this full-dimensional summand gives growth at least √(2(k−2)n)+(k−2)/2≥√(pn)>3p. The two possible estimates are used only as cardinality inequalities.

**An occupied interior site of A.** We need x+y−t≥2√(t(n+i−2)). If n≤t/9 then the left side is at least t−2p, while the right is at most 2t√2/3. Here 1−2/81>2√2/3. From now on use (3). The identity
$$4t(F(X)+F(Y)-2)=(X+Y-t)^2+(X-Y)^2-t^2\tag{4}$$
supplies a slack of t²−(X−Y)², and x+y−t≥t−2p>0.

If y≥x, apply (4) at X=Y=x, where n+i≤2F(x)+p; t²≥4tp covers the error. If x≥y+t, use n+i≤2i+y−3p≤2F(y)+y−2p≤F(y+t)+F(y), and take X=y+t,Y=y in (4). In both cases X+Y≤x+y and X+Y−t>0.

It remains to consider 0<d=x−y<t. If n>F(x), (1) and y≥t−p give d≤√(tp)+p. Hence d/t≤10/81, and 1−(10/81)²≥4p/t covers both possible errors using (4). Suppose then n≤F(x). If i≤F(y) there is no error. Otherwise |y−t|<√(tp). Set h=t−d. For h≥9p/8, the slack h(2t−h)≥(9p/8)(2t−9p/8)≥2tp covers the one remaining error p/2. For 0<h<9p/8 the sharper comparison is
$$
F(y+t)-F(x)=h(2y+t-h)/(2t)\le (9p/8)(3/2+1/9)<2p.
$$
By (3), n+i≤2F(y)+y−2p=F(y+t)+F(y)−2p≤F(x)+F(y). This proves the assertion.

**A boundary-only companion.** The original Theorem 7 handles n=3, so n≥4. When n≤t/2 use the published boundary inequality (21) for the two boundary subsets A and B∩∂conv B, each of size at least four. Both sets span the plane. Their sumset is included in A+B with the same convex hull, so its triangulation count is a lower bound. Equation (21) gives τ(A+B)≥2(n−2+t−2p−2). Thus x+y−t≥n+t−4p−6. This suffices because
$$
(\sqrt{t}-\sqrt{n-2})^2\ge t(1-1/\sqrt2)^2\ge6p\ge4p+4.
$$
Here 81(1−1/√2)^2>6. For n≥t/2, estimates (2) and (3) give x+y−t≥(2t−2p−2)+(n+3p)−t≥t+n−2≥2√(t(n−2)). This completes the proof. [Böröczky et al., preprint §5, equation (21)](https://arxiv.org/pdf/1812.04117#page=19) · [Published article](https://doi.org/10.1007/s00454-019-00131-9).

**Scope.** The argument covers any fixed or growing number of occupied interior sites that meets the stated boundary ratio. It does not address a balanced or interior-dominated pair in general. All steps above are uniform. Finite numerical sampling is unnecessary for the proof.

## Formal arithmetic and replay

The [companion Lean 4.33.1 source](../../proofs/planar-triangulation/SparseTransfer.lean) proves the terminal uncapped/capped inequalities, the gain when a positive layer precedes a nonempty tail, the normalized upper end of the deficiency window, and the final transfer for interior companions satisfying (3). The last theorem is named `PlanarTriangulation.Sparse.sparse_transfer`. Its hypotheses are precisely the scaled cardinality inequalities, the upper-window implications, x,y≥t−p, i≤n and (3). The geometric bounds, their applications to the associated graded dimensions, and the two small-size/boundary regimes above are written proofs. Each of the five Lean theorems compiles with warnings as errors and lists only propext, Classical.choice and Quot.sound.
