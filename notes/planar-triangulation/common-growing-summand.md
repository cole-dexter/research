# Eventual exact addition for saturated polygons with a common growing summand

Cole Dexter and GPT 6.2 Astra · technical note · December 2, 2026

The argument below applies classical results about integral closure of ideals to the triangulation question. Its final section gives the primary attribution and an elementary verification.

Fix one full-rank planar lattice, identified with ℤ². For a set S let Sℤ=S∩ℤ². Let R be a full-dimensional lattice polygon and P,Q arbitrary nonempty compact lattice polytopes (points and segments allowed). There is a finite, effective integer N depending only on R,P,Q for which
$$
 (kR+P)_{\mathbb Z}+(lR+Q)_{\mathbb Z}
   =((k+l)R+P+Q)_{\mathbb Z}
 \qquad(k,l\ge2,\ k+l\ge N).
$$
Hence Pick's formula and the classical area Brunn–Minkowski inequality prove the triangulation conjecture for every such pair. The summands are filled in the same lattice. The degree threshold permits a fixed k≥2 and unbounded l, as well as nearly equal degrees. No compatibility between the normal fans of P and Q is assumed.

## An integral decomposition for polyhedra with a common recession cone

For a pointed, full-dimensional rational planar cone C and nonempty compact lattice polytopes P,Q, one has
$$
 (P+C)_{\mathbb Z}+(Q+C)_{\mathbb Z}=(P+Q+C)_{\mathbb Z}.
$$
Choose a primitive lattice ray strictly inside C and use it as the positive vertical coordinate in a lattice basis. Each of P+C and Q+C is the epigraph of a finite convex piecewise-affine function f or g defined on the entire horizontal axis. All finite breakpoints are lattice abscissae and the corresponding values are integers: each breakpoint is a vertex of the polyhedron, which is a vertex of the bounded integral summand plus the origin.

For integral target (X,Y) on the right, minimize f(s)+g(X−s). This function attains its minimum at a breakpoint. Indeed if α₋<α₊ are the two slopes of the rays bounding C, the function has limiting slopes α₋−α₊<0 and α₊−α₋>0 at the two ends; the piecewise-affine function is coercive. The minimum is at most Y because P+C+Q+C is the target polyhedron. At a breakpoint s, either (s,f(s)) is an integral vertex or (X−s,g(X−s)) is one, and s is integral in either case. Subtract the integral vertex from (X,Y). The remaining height is at least the other lower profile at its integral abscissa, giving an integral decomposition exactly. This proof uses no assertion about rounding an arbitrary real minimizer.

## Passing from the local cones to large sums

Write V for the vertices of R and hV for sums of h vertices with repetition, with 0V={0}. For each d≥3 and any compact lattice polytope T,
$$
 (dR+T)_{\mathbb Z}= V + ((d-1)R+T)_{\mathbb Z}.
$$
For a real decomposition choose the dR component and express it by at most three vertices with nonnegative coefficients summing to d (planar Carathéodory). A coefficient is at least one, so subtracting this lattice vertex leaves a lattice point of (d−1)R+T. The reverse inclusion is direct.

Let A₂=(2R+P)ℤ, B₂=(2R+Q)ℤ and W₄=(4R+P+Q)ℤ. For each z∈W₄ and v∈V, put C=cone(R−v). It is full-dimensional, rational and pointed, and z−4v belongs to P+Q+C. The local lemma gives z−4v=a+b, a∈(P+C)ℤ, b∈(Q+C)ℤ. As C is the increasing union of the dilates K(R−v), one can choose an integer K≥2 with a∈P+K(R−v) and b∈Q+K(R−v). Take a single K for the finitely many z,v. Peeling the integral points a+Kv and b+Kv down to 2R gives, with J=2K−4,
$$
     z+Jv\ \in\ A_2+B_2+JV \qquad(z\in W_4,\ v\in V).
$$
Every step is effective: enumerate J=0,2,4,… and test this displayed inclusion by finite lattice arithmetic for all z,v; the proof ensures termination. With J=0 take N=4; otherwise take N=5+|V|(J−1). A lattice point in (k+l)R+P+Q can be peeled to z∈W₄ plus k+l−4 vertices. If J>0, some v occurs at least J times by pigeonhole. Replace z+Jv by the preceding expression. The resulting k+l−4 vertex contributions can be split freely into k−2 for A₂ and l−2 for B₂, giving the required representation. The J=0 case needs no repetition.

## Effect on the triangulation question and the limits of the statement

For full lattice supports Pick gives τ=twice the area. Exact integer decomposition permits direct application of the continuous inequality to the two polygons. The known theorem of Haase, Nill, Paffenholz and Santos gives exact integer decomposition when the normal fan of one summand refines the other's, with no large-degree condition; the present hypotheses allow incomparable fans. Carathéodory peeling is also the elementary stabilization used in the earlier fixed-summand note. No assertion of publication priority for the asymptotic integer-decomposition result is made. [Haase–Nill–Paffenholz–Santos, Theorem 1.1](https://doi.org/10.37236/886)

For example take R the unit square, P=[0,(1,1)] and Q=[0,(1,−1)]. The polygons kR+P and kR+Q have incomparable normal fans for every k. Each has area k²+2k and their geometric sum has area 4k²+8k+2 (add the determinants of the zonotope generators). Thus the continuous area surplus above the Brunn–Minkowski square is exactly two for every k, while both sets grow in two dimensions. This illustrates why domination by a linearly growing area margin on a fixed nonhomothetic dilation ray does not cover the near-homothetic situation. The theorem proves there are eventually no holes, even in this bounded-surplus setting.

Large dilation of two unrelated saturated polygons alone cannot guarantee elimination of their holes. For L≥4 let P have vertices (0,0),(L,0),(L,L−1), and let Q be the unimodular shear (x,y)↦(x,y+Dx) of P, D≥2 integral. At height x=0 each dilation kP or lQ has only the origin. At x=1 its respective integer ordinates are exactly 0 and D. Consequently the geometric sum of these dilations contains all (1,j), 1≤j≤D−1, and none is a sum of lattice sites. This persists for every k,l≥1, and the number can be made arbitrarily large with D. Both underlying polygons contain interior lattice sites, and their intrinsic difference lattices are the full ℤ². These are obstructions to a claim of saturation for unrelated rays, rather than counterexamples to the triangle inequality.

The sufficient threshold is uniform in k,l for the specified R,P,Q. It does not cover arbitrary sites omitted by a nonsaturated companion, and it does not establish the unrestricted triangulation conjecture.

The [exact checker](../../checks/planar-triangulation/common_growing_summand.py) runs under standard Python 3. It certifies the finite J=0 criterion for the square/diagonal example, so every k,l≥2 is covered there. It also checks the missing lattice sites in 54 finite dilation examples. The infinite claims use the arguments above.

## Algebraic provenance

The cone product is the planar monomial case of Joseph Lipman's Theorem 7.1. Over ℂ the affine normal toric surface attached to C has rational singularities. Translate P+C and Q+C by lattice vectors deep enough in C that they define monomial ideals of ℂ[C∩ℤ²]. These ideals are integrally closed by the Newton polyhedron criterion. The integral closure of their product has Newton polyhedron P+Q+C, with the same translating vectors added. Lipman's product theorem makes the product itself integrally closed. The passage from equality on the vertex charts to equality in all sufficiently high degrees is the usual graded saturation argument. In the elementary proof the finite seeds W₄ generate the target graded module over the ring generated by the vertices in degree one, and the condition z+Jv kills its cokernel on every such chart. The pigeonhole threshold annihilates the cokernel in high degree. The contribution recorded here is the elementary application and its explicit effective criterion. [J. Lipman, *Rational singularities with applications to algebraic surfaces and unique factorization*, Theorem 7.1, 1969](https://www.numdam.org/article/PMIHES_1969__36__195_0.pdf#page=16)
