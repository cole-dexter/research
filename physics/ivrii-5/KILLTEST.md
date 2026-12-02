# KILLTEST: Ivrii period 5 by mechanical prolongation

Status: COMPLETE, time-boxed (about 2h50 of work). Verdict in section 6. Sections were appended as work proceeded.
Date: 2026-12-02. Working directory: /home/user/research/physics/ivrii-5/

## 0. Log

- Found lit/ with 12 PDFs+txt left by the interrupted agent, code/ empty.
- arxiv.org reachable via curl; export.arxiv.org API returns 403. GK JMD 2012 paper and both
  Baryshnikov-Zharnitsky papers are NOT on arXiv (searched arXiv listing by title/author); the publisher PDF of GK
  could not be fetched (404 on the direct link; a second attempt was blocked by the sandbox policy). So GK's
  Theorem 28 / Definition 13 are known to me only through Glutsyuk's arXiv:1405.5990 section 5.2, which restates
  and reuses them, and BZ only through Landsberg's lecture notes math/0609504 (joint work, reproduces the EDS).
- (checkpoint, about 1h30 in) code/jets.py written and validated against ray tracing; period 3 recovered symbolically;
  period 4 generic stratum dies at order 4. Details below.

## 1. The reduction (task 1)

Sources actually read: Landsberg math/0609504 (sections 4, 9, 10: the Baryshnikov-Zharnitsky EDS and its period-3
computation); Glutsyuk arXiv:1405.5990 (intro, section 5.1-5.2 in full: the Cartan-prolongation proof of the C^4
classification, which restates Kudryashov's argument from GK JMD 2012 section 2); Glutsyuk arXiv:1309.1849
(intro); Callis arXiv:2209.11721 (abstract, intro). NOT read (not obtainable): GK JMD 2012 itself, BZ 2003/2005,
BZ Math. Res. Lett. 2006, Rychlik, Stojanov, Vorobets, Wojtkowski. Attributions to those are second-hand.

What the literature states (read):
- BZ/Landsberg: Sigma = (R^2)^n, coframe (eta^i, psi^i), Birkhoff distribution Delta = ker{psi^i} (each vertex moves
  along the exterior bisector). Open sets of n-periodic orbits <-> integral surfaces of Delta with eta^i ^ eta^(i+1)
  != 0. The space of admissible integral 2-planes at a point has dimension n-3; Cartan's test fails by one, so
  prolongation is needed for every n. For n=3 the unique integral plane has nonzero torsion (6 l1 c1 c2 s1 s2).
  Landsberg (2006) calls n=4 "work in progress"; he works in the analytic category and says non-existence
  results there "imply non-existence of smooth solutions" (this is true only for finite-jet obstructions).
- Glutsyuk 1405.5990 Remark 1.1 / Remark 5.4: for piecewise-ANALYTIC boundaries, positive measure of k-periodic
  orbits is equivalent to non-empty interior (k-reflectivity). For smooth boundaries this equivalence is NOT
  automatic; GK handle it for k=4 by: (i) a C^3 surface S of 3-edge orbits containing a positive-measure set of
  periodic ones is a "pseudo-integral surface" (GK Def. 13) of the analytic Birkhoff distribution; (ii) after two
  Cartan prolongations the system is a regular 2-plane field E~ on a 9-dimensional space J_2 away from
  Lambda = {l1 l3 = l2 l4} (Lemma 5.16); (iii) GK Theorem 28 (not read; used as a black box in 1405.5990) then
  gives an ANALYTIC integral surface, and (iv) the analytic case is excluded by a global complex-analytic argument
  (analytic continuation to degenerate quadrilaterals), not by a local computation. The regularity stated is C^4
  germs in 1405.5990.
- The complexified problem has solutions for k=4 (Glutsyuk's classification: a line plus symmetric curves; four
  concurrent lines; two confocal conics a=c, b=d). They are real pseudo-billiards with an even number of "skew"
  reflections. Usual and skew laws lie on the same irreducible component R+ of the complex phase space
  (Prop. 5.13), so NO purely algebraic (complex) prolongation can prove period 4: the complex tower does not
  terminate in inconsistency; real sign conditions (all edge lengths positive) must be used at the end.
- Odd k: Glutsyuk conjectures there are no complex k-reflective billiards for odd k, proves k=3, and for odd k
  only algebraic mirrors without isotropic points at infinity (1309.1849 Thm 1.8, 1.9).
- 1309.1849 Remark 1.1 says the analytic regular convex single-curve case is known for all periods (ref [13]
  there, not read). So the open content is: piecewise-analytic / several analytic germs, and smooth.

What I verified myself (elementary, independent of GK Theorem 28):
- Claim R. Let the boundary be C^(N+1) so that F = T^k is C^N on the open phase cylinder. If Per_k has positive
  measure, then at every Lebesgue density point x of Per_k the N-jet of F at x equals the N-jet of the identity.
  Proof: F - id is C^N and vanishes on a set K with density point x. Its degree-N Taylor polynomial P at x is
  o(r^N) on K cap B_r(x), whose relative measure tends to 1; by a Remez-type inequality sup_{B_r}|P| <= C(N)
  sup_{K cap B_r}|P| = o(r^N), so P = 0. (Standard; this is the mechanism behind the period-3 proofs as I
  understand them, memory-based for those papers.)
- Consequence: positive measure in the C^infinity class yields a FORMAL solution: a real periodic k-gon (all edge
  lengths > 0, all reflections transversal) and mirror jets of all orders at its vertices with j^N(T^k) = id for
  every N. It does not by itself yield an analytic integral surface. Therefore:
  (a) a finite-order obstruction on the whole real admissible region proves period k for C^(N+1) boundaries with
      positive measure included, with no piecewise-analyticity assumption;
  (b) if the proof of the analytic case is NOT pointwise-formal (e.g. uses global analytic continuation as
      Glutsyuk's k=4 complex proof does), then the smooth positive-measure case needs a GK-Theorem-28 type bridge
      (pseudo-integral surface => analytic integral surface), which requires the tower to become a regular
      finite-type (Frobenius-candidate) system outside an explicitly controlled singular set. For k=4 this took
      two prolongations by hand. For k=5 nobody has done it.
  (c) If only the analytic case were handled, what remains unproved is exactly Ivrii's statement for
      C^infinity boundaries: non-analytic boundaries with a positive-measure (nowhere dense or not) set of
      5-periodic points. For piecewise-analytic boundaries nothing would remain.
- Callis's theorem (j^n(T^q) = id attainable for every n on a dense set of convex domains) does not fix the
  period q; his construction (Newhouse tower) needs q growing with n (as I read the abstract/intro; not checked in
  the body). So it does not contradict a finite-order obstruction at fixed period 5.

## 2. Explicit system and period 3 (task 2)

Formulation used (code/jets.py): jets of the return map rather than Grassmannian coordinates; the tower
V_N = { (polygon, mirror jets up to order N+1) : j^N(T^k) = id } IS the N-th prolongation of the BZ system written
in jet coordinates (fibre of V_1 over a polygon = admissible integral 2-planes: dimension k-3, checked for k=3,4,5).

Coordinates. Periodic k-gon with edge lengths l_j (edge j from vertex j to j+1) and phi_j = angle between the mirror
tangent at vertex j and the edges. p_j = cot(phi_j), q_j = l_(j-1)/l_j. Mirror j: w_j(z) = z + i h_j(z),
h_j = sum_{n>=2} b_{j,n} z^n in the frame where the embedding is P_j + e_(j-1) l_(j-1) (p_j + i) w_j(z).
Reflection law at mirror j (derived by hand, then validated numerically):

    Im{ (1 - i h_j'(z_j))^2 [1 + (p_j+i) w_j - (p_(j-1)-i) q_(j-1) w_(j-1)] [1 + (p_(j+1)+i) w_(j+1) - (p_j-i) q_j w_j] } = 0

It is polynomial, the pivot for z_(j+1) is 1 (no denominators), and the periodicity identity
(z_(k+1), z_(k+2)) = (z_1, z_2) as power series gives at degree n polynomial equations in (p, q, b_{j,2..n+1}),
linear in the top jets b_{j,n+1}. Closure of the polygon is 3 polynomial equations in (p,q) plus prod q_j = 1.
Real billiards (usual law everywhere) = real points with all q_j > 0. A negative q_j is a real pseudo-billiard with
skew reflections (this is where Glutsyuk's confocal-conic 4-reflective examples live), and p_j = +-i is an
isotropic tangent.

Validation (code/validate.py): truncated series versus direct ray tracing with 40-digit arithmetic, random jets;
errors scale exactly as eps^(N+1) at every step for k=3 (N=3), k=4 and k=5 (N=2).

Period 3, fully symbolic triangle (code/period3_sym.py, output code/out_period3_sym.txt):
- order 1 (curvatures): ideal has dimension 2 = dim of triangle shapes, curvatures uniquely determined;
- order 2 (third derivatives): Groebner basis in Q[b (6 jets), p1..p3, q1..q3], 14 generators, Singular 0.06 s.
  The variety is 1-dimensional with 3 components, and EVERY component contains p3^2 + 1 = 0 (isotropic tangent).
  Hence no real triangle (indeed no complex triangle without isotropic tangent lines) carries a 2-jet-identity
  return map: the set of 3-periodic points has measure zero for C^3 boundaries (by Claim R with N=2).
  This recovers Rychlik's theorem mechanically, one prolongation beyond the curvature level, no case analysis.

## 3. Period 4 (task 3)

All runs: 1 core each, < 1 GB. Files: code/strata4.py, code/prolong_num.py, code/sanity_pseudo.py, code/sym_series.py,
code/sym_elim.py; outputs code/out_*.txt.

### 3.1 What was computed

(a) Generic stratum, numeric shape (two random rational convex quadrilaterals, exact arithmetic over Q, jets symbolic):

| order N | new eqs (indep., inferred from the dimension drop) | new unknowns | ideal of jets at fixed shape | terms of new eqs | Singular |
|---|---|---|---|---|---|
| 1 | 4 (3) | 4 curvatures | dim 1, degree 2 | 36 | 0.0 s |
| 2 | 6 (4) | 4 | dim 1, degree 2 | 505 | 0.0 s |
| 3 | 8 (5) | 4 | dim 0, 2 points | 5.4e3 | 0.0 s |
| 4 | 10 (>= 5) | 4 | EMPTY (Groebner basis = 1) | 3.2e4 | 0.2-0.3 s |

So at a generic quadrilateral the tower dies after 4 prolongation levels (jets of the mirrors up to order 5),
mechanically, in about one second including the series (0.7 s). Pattern consistent with N+2 independent equations at order N (the count for a symplectic map tangent to the
identity to order N-1); ranks were not computed separately.

(b) Special real admissible shapes (all q_j > 0) on Glutsyuk-Kudryashov's exceptional set Lambda = {l1 l3 = l2 l4}
(= {q2 q4 = 1} here): kite p=(4/3,1,3/4,1), rhombus, square. The ranks change exactly there (order 2: kite has
dim 1 degree 1; rhombus and square have dim 2), and the tower dies at order 3 in all three cases. So Lambda is
rediscovered as a rank-drop locus, and it is harmless at these three points; I did not prove this on all of Lambda.

(c) Sanity check on a KNOWN 4-reflective pseudo-billiard (type 1 of Glutsyuk's classification: a = c a line, b and d
symmetric; in my chart q1 = q3 = -1, real p): the tower does not die and its dimension at fixed shape is 1,2,3,4 at
orders 1..4, i.e. one new free jet per order, as it must be (b is an arbitrary curve). This confirms both the code
and the structural point of section 1: the complex system HAS solutions; only the sign conditions q_j > 0 separate
real billiards from them.

(d) Fully symbolic shape: the expanded order-n equations have, for k=4, 105 / 4.8e3 / 1.3e5 / 2.0e6 terms at orders
1..4 (degrees 4, 10, 16, 22 in (p,q,b)); series time 0.0 / 0.0 / 1.3 / 41 s. Plain Groebner bases on them are
already slow: orders <= 2 over F_32003 with all 8 shape variables: no result in 60 s (two different block orders;
an earlier run with a worse order was killed after about 3 CPU-minutes); on a 2-dimensional slice of shape space
(p1, p2 fixed) orders <= 2 took 43 s (dimension 3 = 2 + 1, as expected). Order 3 on the slice: see section 6 (log).

### 3.2 What was NOT done

A complete mechanical proof of period 4 needs, beyond (a): the shape-elimination of orders 3, 4, 5 with symbolic
shape. Dimension count (shape 4 + fibre): 5, 5, 4, 2 after orders 1..4, so an (expected) 2-dimensional family
survives order 4 and order 5 is needed generically; on top of that the known complex 4-reflective families
(dimension >= 4, some with infinitely many free jets) survive to all orders and each must be shown to miss
{q_j > 0, p real}. I did not get that far: plain Groebner on the expanded equations is not the right tool. The
equations are linear in the top jets, so the right tool is a triangular / determinantal elimination (fraction-free
linear algebra over Q[p,q,b_low], then regular-chain or real-root certification per stratum). That code does not
exist yet (estimate: 1-2 weeks to write and run for k=4).

Answer to "does it terminate mechanically or need the human case analysis?": the GENERIC stratum terminates
mechanically and trivially (order 4, seconds). The case analysis GK did by hand reappears as (i) rank-drop strata
(Lambda and whatever else the determinantal loci give) and (ii) persistent complex solution families that must be
excluded by real sign conditions. Both are in principle algorithmic (stratify by minors, then real algebraic
geometry), but it is a stratified real-elimination problem, not "run Cartan-Kuranishi and read off 1 in the ideal".
Note that GK/Glutsyuk themselves did NOT finish k=4 by prolongation: they prolonged twice to get finite type and
then used a global complex-analytic argument.

## 4. Extrapolation to period 5 (task 4)

Measured for k=5 (one random rational convex pentagon, F_32003 for the Groebner step): fibre of the tower at fixed
shape has dimension 2 (degree 5) at order 1 and dimension 3 (degree 9) at order 2; orders 3, 4: see section 6.
Numeric-shape series: 0.4 / 5.5 / 70 s for N = 3, 4, 5; new-equation sizes 72, 1.6e3, 1.9e4, 1.6e5, 1.1e6 terms
(factor about 7 per order). Symbolic shape: 276, 2.5e4, 1.2e6 terms at orders 1..3 (factor about 45-90 per order),
series 17 s at N = 3.

Counting with the pattern "N+2 independent equations, k new unknowns at order N" (confirmed for k=3, k=4 and for
k=5 at orders 1, 2):

| order N | fibre dim at a generic pentagon | dim of V_N (shape 6 + fibre) |
|---|---|---|
| 1 | 2 | 8 |
| 2 | 3 | 9 |
| 3 | 3 | 9 |
| 4 | 2 | 8 |
| 5 | 0 | 6 |
| 6 | empty | 3 |
| 7 | | empty (expected, generic points only) |

- Variables: 10 shape variables (6-dimensional variety) + 5 jets per order; through order 7 that is 35 jets.
- Expected prolongation order: 6 to kill a generic pentagon, at least 7 to kill everything if no stratum
  misbehaves (mirror jets of order 8, so the theorem would be for C^8 boundaries). On rank-drop strata the order
  is a priori unbounded (Kuranishi gives no bound), and for k=4 such strata do carry genuine complex solutions.
- Compute. (i) "Generic pentagon is not 5-reflective to order 6": needs the order-5 fibre (0-dimensional,
  degree unknown, at least 9) and one more order at one numeric shape. With successive elimination of the linear
  top jets this is small: my estimate 1e1-1e3 core-hours, < 100 GB (the brute-force route, expanding 7e6-term
  order-6 equations in 25 jets and calling a Groebner engine, is NOT viable; order 3 with 15 jets was already not
  instantaneous). This step proves nothing about Ivrii, only that the reflective locus is a proper subvariety.
  (ii) The theorem needs the shape-elimination ideals of V_5, V_6, V_7 in 6 shape parameters + 3 fibre parameters:
  codimension 1, 3, 6+ determinantal varieties whose defining polynomials come from 1e6-1e12-term expanded
  equations (extrapolating the factor 45-90 per order). They can only be handled by evaluation/interpolation and
  modular methods; degrees are unknown; then every component of every stratum must be certified to have no real
  point with q_j > 0 (and non-convex sign patterns of p_j: pentagrams and non-convex mirrors are admissible), or
  be prolonged further. My honest estimate is 1e5-1e7 core-hours IF the strata are few and of moderate degree,
  and unbounded otherwise. I have no data that bounds the number or degree of the strata; this estimate is a
  guess, not a measurement.
- Bottleneck: an idea first, compute second. Missing ideas: (1) an a priori description of the degenerate strata
  for k=5 (the analogue of Lambda, of the isotropic-tangent components that already survive for k=3, and of
  whatever complex 5-reflective objects exist: Glutsyuk only conjectures there are none); (2) a termination
  argument on those strata; (3) a real-certification scheme. Compute alone cannot supply (1)-(2).

## 5. Novelty check (task 5), 2 Dec 2026

- arXiv listing search (queries: "Ivrii conjecture billiard", "5-reflective billiard", "pentagonal billiard orbits
  open set", "periodic billiard orbits measure zero period five", "billiard exterior differential system
  periodic", "reflective billiard periodic open set", "k-reflective billiard"): no paper claiming period 5 or
  general k for Euclidean planar billiards. Nearest items: Sharipova 2402.18782 (outer/symplectic billiards);
  Weinreich 2406.16172 (Ivrii for GENERIC ALGEBRAIC domains, all periods, accepted Adv. Math. per its arXiv
  comment; abstract read) - this is prior art for the algebraic-generic case and should be cited; Bialy-Tabachnikov
  2603.05998 (outer length billiards, periods 3, 4; from search snippet); J. L. Gonzalez 2609.28817 (PROJECTIVE
  billiards, constructs reflective examples for every period incl. 5; read abstract+intro; not Euclidean, no
  conflict, but it shows that the projective generalisation of the period-5 statement is false, so any proof must
  use the Euclidean structure); Callis 2209.11721.
- Web search (2 queries with 2025/2026): nothing for period 5; a 2024 source states period 5 is open; Gutkin's
  2006 announcement (math/0612039, in lit/) is reported by a later survey as containing a mistake (search snippet,
  not verified by me).
- Zenodo API: "Ivrii" AND billiard -> 1 hit, 10.5281/zenodo.24700946 (1 Dec 2026), three-periodic OUTER SYMPLECTIC
  billiards. Title-restricted queries for Ivrii / periodic billiard measure: 0 hits.
- hexagonmath.org/search: q=Ivrii 0 works; q=billiard 8 works (all 8 titles read: self-avoiding billiards, regular-pentagon
  POLYGONAL billiard trajectories, five on rational triangles, point billiards), none on Ivrii or smooth tables;
  q=reflective 1 (category theory).
- Conclusion: no claim of period 5 or general k found. Not exhaustive (MathSciNet/zbMATH not accessible).

## 6. Late log, verdict

- Runs stopped at the time box (about 2h50): (i) k=5, numeric pentagon, order 3 Groebner basis (15 jets, 1.9e4
  terms, F_32003): no result after about 2.4 CPU-minutes (the sandbox gave each process about 45% of a core);
  (ii) k=4, order 3 on a 2-dimensional shape slice (F_32003): no result after about 2.3 CPU-minutes. So the k=5
  fibre dimensions at orders >= 3 in the table of section 4 are predictions, not measurements.
- Not attempted: structured (triangular) elimination; any order >= 3 computation for k=5; any real-root
  certification; reading GK JMD 2012 and BZ in the original.

### Verdict: NO-GO for "complete proof of period 5 in 8 weeks"; conditional GO only for a reduced target

What survived the kill-test:
1. The reduction is sound and better than feared: positive measure + C^infinity gives a formal solution at a real
   admissible polygon (Claim R), so a pointwise finite-order obstruction on all real strata would prove the full
   smooth statement, not only the analytic one.
2. The system is explicit, polynomial, denominator-free and validated; period 3 falls out in 0.06 s.

What killed the proposed attack as stated:
3. "Show the system has no integral surfaces by prolongation" is false as an algebraic statement already for k=4
   (complex solutions exist; verified numerically on a known pseudo-billiard) and is only conjectural for k=5.
   Even for k=3 the complex tower is non-empty (isotropic-tangent components). The proof must be a stratified
   REAL elimination with sign conditions.
4. Period 4 was not recovered mechanically in the time box; only its generic stratum (order 4, 1 s) and three
   special points. The published k=4 proof does not finish by prolongation either.
5. For k=5 the generic stratum needs order 6 and the full problem order >= 7 in 6 shape + 3 fibre dimensions, with
   unknown degenerate strata and no termination bound. Expression sizes grow by 45-90x per order symbolically.

Probability estimates (subjective):
- complete proof of period 5 (smooth, positive measure) in 8 weeks: about 2%;
- same restricted to "no open set, analytic germs": about 3%;
- mechanical re-proof of period 4 by stratified real elimination in 2-3 weeks: about 50%;
- "generic pentagon is not 5-reflective, the 5-reflective locus has codimension >= 3 in shape space" (order 6-7 on
  the generic stratum, computer-assisted): about 50% in 8 weeks; modest novelty, it is not Ivrii for period 5.

Conditions under which continuing is defensible: (1) first finish period 4 by the structured elimination,
including every stratum and the sign certification; if that needs human case analysis comparable to GK, stop;
(2) only then run the k=5 generic stratum to order 6 and enumerate rank-drop strata at orders 1-4; stop if a
stratum of dimension >= 4 with unbounded prolongation order appears.
