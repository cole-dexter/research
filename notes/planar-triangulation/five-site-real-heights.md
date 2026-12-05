# A projection with four real heights and the growth of its sumsets

Technical note · Cole Dexter and GPT 6.2 Astra · 2 December 2026

A five-term arithmetic progression in this note is \(\{c,c+d,c+2d,c+3d,c+4d\}\) with \(c\in\mathbb R\), \(d>0\).

## Choosing the height

**Projection lemma.** Let \(B\) consist of the three vertices of a nondegenerate real triangle and two distinct strictly interior points \(p,q\). There is a nonconstant affine height \(h:\mathbb R^2\to\mathbb R\) for which \(T=h(B)\) has four elements and is contained in no five-term arithmetic progression. Consequently one height occurs twice, and the other three occur once.

Write \(r_i,s_i\) for the barycentric coordinates of \(p,q\), respectively. Take as height the \(i\)-th barycentric coordinate, constant on the edge opposite the \(i\)-th vertex. Its occupied heights are \(0,r_i,s_i,1\). Each interior coordinate is strictly between zero and one. When \(r_i\ne s_i\) these four heights fit inside a five-term progression if and only if \(r_i\) and \(s_i\) are integer multiples of \(1/D\) for the **same** integer \(1\le D\le4\). Indeed, the difference between the indices of the terms 0 and 1 must be some \(D\le4\), and the step of the progression is then \(1/D\). Conversely, the progression beginning at zero with that step contains all four sites. This criterion allows arbitrary real coordinates. In particular a changed irrational coordinate immediately gives a valid projection.

Suppose every changed coordinate fails to give a valid projection. The possible unordered pairs are precisely
\[
 (1/3,2/3),\qquad (1/4,1/2),\qquad (1/2,3/4),\qquad(1/4,3/4).
\]
Every pair sums to at least \(3/4\), whereas the two coordinate rows together sum to 2. Hence at most two coordinates change. Because \(p\ne q\) and both rows sum to one, exactly two change, by opposite increments of the same magnitude. An increment of magnitude \(1/3\) forces both pairs to be \((1/3,2/3)\), leaving zero for the unchanged coordinate. An increment of magnitude \(1/2\) similarly forces \((1/4,3/4)\) twice, with the same contradiction. For magnitude \(1/4\), the pair types are \(L=(1/4,1/2)\) and \(U=(1/2,3/4)\). With the requisite opposite orientations, the sums of the two coordinates in each row are respectively \(3/4,1,5/4\) for types \(LL,LU,UU\). Thus \(LL\) is the only possibility, and the common remaining coordinate is \(1/4\).

Up to an affine change of coordinates and permuting labels, the vertices are now \((0,0),(4,0),(0,4)\), and the interior points are \((1,2),(2,1)\). The height \(h(x,y)=y-2x\) takes distinct values \(-8,-3,0,4\). The span from \(-8\) to \(4\) is 12. The height \(-3\) occurs a fraction \(5/12\) of that span above \(-8\), reduced denominator 12. The common-denominator criterion therefore excludes any five-term progression. Pulling the height back by the affine change finishes the proof.

## Growth on the real line

**Four-height lemma.** Let \(T\subset\mathbb R\) have four elements and be contained in no five-term arithmetic progression. For every finite nonempty \(S\subset\mathbb R\),
\[
 |S+T|-|S|\ \ge\
 \begin{cases}
 3,&|S|=1,\\
 4,&|S|=2,\\
 5,&|S|\ge3.
 \end{cases}
\]

For \(d>0\) let \(r(d)=|\{x\in T:x+d\notin T\}|\). This counts maximal chains in \(T\) of consecutive step-\(d\) points. Thus \(|T+\{0,d\}|=4+r(d)\). A single chain would put \(T\) in a four-term, hence a five-term, progression. This proves the two-element bound, and the singleton case is immediate.

Translate a triple to \(\{0,g,g+h\}\), with \(g,h>0\). If its sum with \(T\) had size at most seven, the third translate adds a new maximum to the first two and the first adds a new minimum to the last two. Consequently \(r(g),r(h)\le2\), hence both are two. Each step then occurs at least twice as a positive difference of two points of \(T\).

When \(g=h\), \(T\) consists of two maximal step-\(g\) chains. If the chains occupy distinct cosets of the discrete subgroup \(g\mathbb Z\subset\mathbb R\), each gains two points under addition of \(0,g,2g\). In a common coset the gap between the chains must contain at least two missing positions, since zero or one missing position would put all of \(T\) in a five-term progression. The two extensions are therefore disjoint, again giving eight points.

When \(g\ne h\), write \(a,b,c>0\) for the consecutive gaps of \(T\). The multiset of positive differences is
\[
 a,\ b,\ c,\ a+b,\ b+c,\ a+b+c .
\]
If \(a,b,c\) are distinct, only \(a+b=c\) or \(b+c=a\) can cause a repetition, and the two equalities are incompatible. If \(a=b\ne c\), a second repeated value requires \(c=2a\), giving a translate of \(a\{0,1,2,4\}\), contained in a five-term progression. Reflection covers \(b=c\ne a\). Thus \(a=c\) and, after translation, \(T=\{0,a,p,a+p\}\) where \(p=a+b>a\). The case \(p=2a\) is a progression. For all other \(p\), the only repeated differences are \(a,p\), so \(\{g,h\}=\{a,p\}\).

If \(g=a\), the sumset contains the eight sites \(ja+kp\) with
\[
 (j,k)\in\{(0,0),(1,0),(0,1),(1,1),(2,0),(2,1),(1,2),(2,2)\}.
\]
A collision would require \(p/a\) to be the ratio of positive integers at most two. As \(p>a\), only \(p=2a\) could do so. This reasoning applies equally to incommensurate \(a,p\). Interchanging the two coefficients gives the same eight-site bound when \(g=p\). This concludes the triple proof. For larger \(S\), append points to its least triple in increasing order. Each new point supplies a strictly larger maximal sum.

For \(T=\{0,1,4,5\}\) and \(S=\{0,\ldots,m-1\}\), equality holds at every size \(m\ge1\). Four-point subsets of a five-term progression attain at most seven sums with a suitably spaced three-term progression. [Independent integer cases and complete short-pattern exception list](one-dimensional.md)

## Application to compression

In applying the projection lemma, the linear part of \(h\) has the same fibers and translates \(T\) by a constant. Choose that part as the height and choose any independent linear horizontal coordinate along the fibers. For each occupied height of any finite planar \(X\), replace the finite set of along-fiber coordinates by \(0,\ldots,m-1\) where \(m\) is its cardinality. Do the same for \(B\). For fixed output height, each pair of old fibers of sizes \(m,k>0\) contributed at least \(m+k-1\) sums by the ordered one-dimensional inequality. The new pairs give initial integer intervals, so their union has exactly the maximum of these \(m+k-1\). Thus compression cannot enlarge a sumset. It also preserves both input cardinalities.

Let \(S_j\subset\mathbb R\) be the real heights of compressed \(X\) present at integer along-fiber coordinate \(j\), with \(S_{-1}=\varnothing\). The compressed \(B\) has level zero equal to \(T\) and level one equal to the unique double height \(\{t_0\}\). Consequently the sumset at level \(j\ge0\) is exactly
\[
 (S_j+T)\ \cup\ (S_{j-1}+t_0).
\]
Writing \(u_j=|S_j|\) and \(c_j\) for the size of this output level minus \(u_j\), the four-height lemma gives \(c_j\ge k(u_j)\) with \(k(0)=0,k(1)=3,k(2)=4,k(u)=5\) for \(u\ge3\). The second term gives \(c_j\ge u_{j-1}-u_j\). All costs are nonnegative and all levels have finite support. Summing after level \(j\) gives \(\sum_{l>j}c_l\ge u_j\). These are exactly the hypotheses of the scalar layer-budget argument. They hold without any restriction on the rational rank of \(B\) or on the heights of the test set \(X\).
