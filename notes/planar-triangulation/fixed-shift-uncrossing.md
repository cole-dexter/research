# An obstruction to fixed-shift repartition of nested lattice sets

Cole Dexter and GPT 6.2 Astra. Technical note.

One way to approach the Matolcsi–Ruzsa inequality is to move a translate of the smaller set and redistribute sites while retaining inclusion of sumsets. We describe exactly which sites must move together in such a redistribution. When the smaller set fills a Minkowski summand of the larger hull, one output must contain the entire larger input, for **every** translation. For the triangular family below, any nontrivial redistribution strictly lowers the target. Its actual sumset fills the output polygon. [Original conjecture](https://arxiv.org/abs/1812.04117) · [Why strict containment matters](strict-containment.md)

## Which sites must stay together

Let $A,B$ be finite sets, fix a translation $x$, and write $Y=B+x$, $C=A+Y$. A *repartition* is a pair $A',Y'$ with the same union and intersection as $A,Y$ and with $A'+Y'\subseteq C$. For example, $A'=A\cup Y$, $Y'=A\cap Y$ meet all three conditions, since a point of the intersection can be used in either original summand.

Make a graph on the exclusive sites $A\mathbin{\triangle}Y$ by joining distinct $p,q$ when $p+q\notin C$. The repartitions correspond exactly to assignments of its connected components to the two outputs. Each exclusive site must occur on just one side, and a forbidden pair cannot be split. Conversely, if no forbidden pair is split, the other sums are permitted. This includes every pair with a site in $A\cap Y$, since that site was in both original summands. A doubled exclusive site cannot occur as a cross sum.

**Exterior component theorem.** Let $A,B$ belong to a planar lattice $\Lambda$, with $P=\operatorname{conv} A$ and $Q=\operatorname{conv} B$. Suppose $B=Q\cap\Lambda$ and $P=Q+R$ for a full-dimensional convex polygon $R$, allowing any translation to be absorbed into $R$. For every real shift $x$, one output of every repartition contains $A$.

For $x\notin\Lambda$, the sum of any two sites of $A$ belongs to $\Lambda$, whereas $C\subset x+\Lambda$. Thus all sites of $A$ are exclusive and form a clique. For $x\in\Lambda$, let $h_P$ denote the support function and put
\[
 D_x=\{u\in S^1:h_P(u)>h_{Q+x}(u)\}
     =\{u:h_{R-x}(u)>0\}.
\]
This set is the circle or a connected open arc. Its complement consists of the unit vectors in the closed polar cone $\{u:u\cdot r\le0\ \forall r\in R-x\}$. That cone contains no line since $R$ has interior. Its unit directions are empty, a point or a closed arc of length less than $\pi$.

Every maximizing vertex of $P$ at a direction in $D_x$ lies outside $Q+x$. At the normal of an exposed edge in $D_x$, the sum of the two endpoints has supporting value $2h_P(u)>h_P(u)+h_{Q+x}(u)$, so the endpoints are joined. As $u$ runs along the connected set $D_x$, these links put all its maximizing vertices in one component. Since $B$ is filled and $x\in\Lambda$, each $a\in A\setminus Y$ lies outside $Q+x$. Choose $u$ with $u\cdot a>h_{Q+x}(u)$ and a maximizing vertex $v$ of $P$. Then $u\in D_x$ and, if $a\ne v$, the same inequality forbids $a+v$. The entire exclusive part of $A$ belongs to the component. The common sites belong to both outputs, proving the theorem.

There is also a fixed-shift conclusion for sparse $B$. Whenever $Q+x\subset\operatorname{int}P$, all directions are in $D_x$, so the same graph argument puts every site of $A$ outside $Q+x$ in a single component. This assertion allows the other exclusive sites of $A$ to lie in further components.

## Consequence for the triangulation target

Suppose each input has exactly three occupied sites on its hull boundary, and $n=|A|\ge m=|B|$. For a noncollinear $N$-site set $X$ with $b$ occupied boundary sites, Euler's formula gives $\tau(X)=2N-b-2\le2N-5$. Under the hypotheses of the theorem the two output sizes, after ordering the output containing $A$ first, are $n+h,m-h$ with $h\ge0$. If both outputs are noncollinear, then
\[
 \sqrt{\tau(A')}+\sqrt{\tau(Y')}
 \le\sqrt{2(n+h)-5}+\sqrt{2(m-h)-5}
 \le\sqrt{\tau(A)}+\sqrt{\tau(B)}.
\]
The last inequality is strict for $h>0$ by strict concavity. If $h=0$, the output containing $A$ is exactly $A$; fixed union and intersection then force the other output to equal $Y$. Hence inclusion of sumsets and a nontrivial repartition alone cannot transfer the desired lower bound from the new pair to the old one. An argument could still exploit how many sites the repartition discards from the sumset.

## A family with unboundedly many missing interior sites and a complete sum

Let $Q=\operatorname{conv}(0,u,v)$ be a lattice triangle with all edges primitive and $j\ge1$ interior lattice sites. Take $P=2Q$, $B=Q\cap\Lambda$ and
\[
 A=\operatorname{vert}(P)\ \cup\
       \big((\operatorname{int}P\cap\Lambda)\setminus\operatorname{int}Q\big).
\]
Both inputs have three occupied boundary sites. Pick's theorem gives $t=\tau(B)=2j+1$ and $|\operatorname{int}(2Q)\cap\Lambda|=4j$, so $T=\tau(A)=6j+1=3t-2$. Exactly $j$ lattice translations put $Q$ strictly inside $P$: from the three supporting inequalities of $Q$, $Q+x\subset\operatorname{int}(2Q)$ is equivalent to $x\in\operatorname{int}Q$. Translating $B$ by any one of these gives a literally strictly nested input pair. Translation only translates its sumset, and the obstruction applies to subsequent shifts as well.

In this example $A+B=(3Q)\cap\Lambda$. Every lattice site in $Q$ uses the anchor $0\in A$. A lattice site $z\in 2Q\setminus Q$ can use $z+0$, except at the omitted edge midpoint $u+v$. Indeed, $u,v$ are the only other nonvertex boundary sites of $2Q$. For any $b\in\operatorname{int}Q\cap\Lambda$ the point $u+v-b$ lies in $\operatorname{int}(2Q)\setminus Q$, as its two coefficients in the basis $u,v$ are positive and sum to more than one and less than two. This represents $u+v$.

Lastly, a lattice point $z\in 3Q\setminus 2Q$ has a representation $p+b$ with $p\in2Q\cap\Lambda$, $b\in B$. To see this, triangulate $Q$ using all lattice sites; Pick makes every triangle unimodular. The barycentric coefficients of $z$ in three times one such triangle are nonnegative integers summing to three, giving three summands in $B$. In particular $p\notin Q$, and the only possible omitted $p$ is $u+v$. If $b$ is interior, write $z=(u+b)+v$, where $u+b$ is interior to $2Q$ and lies outside $Q$ because $z\notin 2Q$. If $b=u$ or $v$, use $2u$ or $2v$ as the first term. The remaining possibility $b=0$ contradicts $z\notin 2Q$. This proves completeness. It persists on adding arbitrary sites of $P\cap\Lambda$ to $A$, so for all these enlargements $\tau(A+B)=9t$ and $\tau(A)\le4t$.

For $\Lambda=\mathbb Z^2$, take $u=(N,1)$ and $v=(1,N+1)$ for any $N\ge2$. All three sides are primitive and $t=N^2+N-1$, giving unbounded $j$ at bounded $T/t$. The exact checker constructs the inputs and their sums for $2\le N\le15$. For $2\le N\le6$ it also checks the exterior graph for every lattice shift in $P-Q$, the exact finite range in which the two hulls can meet. There are 710 such shifts across the five examples, 595 with intersecting supports. Outside $P-Q$ a strict separating normal joins every other site of $A$ to the same maximizing vertex. Run `python3 -I checks/planar-triangulation/fixed_shift_uncrossing.py` from the repository root. [Standard-library checker](../../checks/planar-triangulation/fixed_shift_uncrossing.py)
