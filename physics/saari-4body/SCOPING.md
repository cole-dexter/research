# Saari's conjecture for the Newtonian four-body problem: scoping study

Date: 2026-12-01/02. Scope: novelty check, mathematics of the known n = 3 proofs and their n = 4 analogue,
small feasibility experiments, GO / NO-GO verdict.
All scripts and logs are in `scripts/`, downloaded sources in `dl/`.

**Saari's conjecture (1970).** Every solution of the Newtonian n-body problem whose moment of inertia
I = sum m_i |q_i|^2 (centre of mass at 0) is constant is a relative equilibrium (all mutual distances constant).

## 0. Bottom line

| Target | Open today? | Verdict |
|---|---|---|
| (i) planar n = 4, equal masses | open (confidence ~90%) | NO-GO as a full theorem on a weeks-to-two-months horizon; GO only for a bounded 2-week probe (section 4) |
| (ii) planar n = 4, all positive masses | open (~90%) | NO-GO |
| (iii) spatial n = 4 (R^3) | open (~90%) | NO-GO |
| first milestone: centrally symmetric ("parallelogram") planar 4-body problem, masses (m, m, mu, mu) | no prior result found | GO (1-2 weeks), modest value |

The decisive obstacle for (i)-(iii) is the size of the elimination problem, not novelty and not the size of the
equations themselves: n = 3 planar needs two time derivatives of U and a zero-dimensional system of degree 288
(measured); n = 4 planar needs six derivatives, 11 reduced unknowns (17-32 as a polynomial system), polynomials of
degree 74 with ~9,000 terms, and the finiteness has to be proved for every value of 2 (equal masses) or 5
(general masses) parameters. Even the 3-degree-of-freedom symmetric sub-case did not yield to a Groebner basis
computation in the time available here (section 3b).

Two things could not be done and limit the study:
- Moeckel's two Saari papers could not be downloaded (`www-users.cse.umn.edu`: TLS chain failure through the
  session proxy and host not resolvable by the fetch tool; `www.ams.org`: bot check, HTTP 403; `aimsciences.org`:
  empty PDF). Section 2.3 is therefore reconstructed from Moeckel's two 2024-25 papers that reuse the same machinery
  (read in full from arXiv sources), from secondary descriptions, and from my own re-derivation. Numbers specific to
  the 2005/2008 papers (facet counts, mixed volumes) are **not** quoted because I could not verify them.
  The hosts would have to be allowed in the session's network settings to close this gap.
- hexagonmath.org's API requires an ORCID sign-in; only its public HTML search could be used.

Two requested numbers are also missing: the mixed volume and the number of tropical cases for n = 4 were not computed (2.4 gives
anchors instead), and the counterexample search (3c) turned out not to be diagnostic.

## 1. Novelty check

Protocol: each source queried directly on 2026-12-01; "read" = abstract/full text read, "snippet" = search result only.

| # | Source | How queried | Outcome |
|---|---|---|---|
| 1 | arXiv listing search (all fields, newest first) | `arxiv.org/search` with "Saari's conjecture", "Saari conjecture", "constant moment of inertia", "Saari four-body", "Saari homographic" (the `export.arxiv.org/api` endpoint returned 403 through the proxy) | 9-18 hits per query; nothing on n = 4. Items A-D below |
| 2 | hexagonmath.org | public HTML search (`/search?q=`): Saari, Saari's conjecture, constant moment of inertia, relative equilibrium/equilibria, homographic, Moeckel, inertia (13 hits), body problem (5 hits), celestial mechanics (2 hits) | no Saari item. The 5 n-body deposits are on central configurations (item G) |
| 3 | Zenodo API | "Saari's conjecture", title:Saari, Saari AND conjecture, title "moment of inertia" + body | 2 relevant records (items E, F), neither on n = 4 |
| 4 | palomar-registry.org | `data.palomar-registry.org/api/v1/results?q=` Saari, moment inertia, n-body, relative equilibrium, central configuration, three-body | no Saari entry among 1815 results; two Lean-verified 4-body central-configuration results (item G) |
| 5 | github.com/openai/math `CONTENTS.md` | downloaded (649 kB), grep Saari / inertia / n-body / central configuration / relative equilibri | no Saari, no n-body item ("Saari" occurs only as a cited author in a maximal-operator preprint) |
| 6 | anthropics/formal-math | README read | 5 projects (zeta zeros, 3SUM, ETH, VP vs VNP, lattices); nothing on celestial mechanics |
| 7 | google-deepmind/formal-conjectures | GitHub code search `Saari repo:...` | 0 hits: Saari's conjecture is **not stated** there |
| 8 | lefttosolve.com | `/api/problems?q=Saari` (0 items; upstream = formal-conjectures), sitemap (50,000 URLs, grep saari/inertia/body), `/physics` page | not listed, not solved. Physics catalogue is empty. Only `wpc-smale-6-central-configurations` is nearby |
| 9 | GitHub repository search | "Saari conjecture", "saari n-body", "saari moment of inertia", "saari conjecture lean", "constant moment of inertia relative equilibrium" | 0 relevant repositories |
| 10 | Web search (5 phrasings incl. 2026 / proof / Lean / AI / four-body / rhombus / parallelogram) | search tool | only the items below; no n = 4 claim |
| 11 | Wikipedia | API: page "Saari's conjecture" does not exist; "Donald G. Saari" (rev. 2026-11-28) and "Florin Diacu" mention the conjecture without any claim of resolution | open |
| 12 | MathOverflow / math.SE | StackExchange API search "Saari conjecture" | MO: 0 questions; math.SE: 2 old questions on the homographic variant |
| 13 | OpenAlex (catches non-arXiv DOIs) | search "Saari's conjecture" from 2023; works citing Moeckel 2005 and 2008 since mid-2024 | 10 hits; relevant ones are A-F and H below |

Relevant items:

- **A. arXiv:2212.09718, P. Tibboel, "A proof of Saari's conjecture"** (read: abstract page). v1 2022-12-19; v5 2024-03-22 withdrawn;
  v6 2026-10-09 and v7 2026-10-14 also withdrawn; comment "The proof is incomplete". The companion arXiv:2212.10148
  ("A proof of Saari's homographic conjecture") has the same history (v4 2026-10-14, withdrawn, "The proof is incomplete").
  The October 2026 activity is two more withdrawn versions, not a repaired proof.
- **B. arXiv:2611.33570, Qinglong Zhou, "Equilibrium finiteness and Saari's conjecture for the planar circular restricted N-body problem"**
  (read: abstract and introduction of the source), 2026-11-25, math-ph, 16 pages. Claim: for a test particle moving in the field
  of N primaries in uniform rotation, constant amended potential implies the particle is at rest in the rotating frame. This is the
  Roberts-Melanson "amended potential" form for a *restricted* problem (one massless body); it does not touch n = 4 with positive masses.
- **C. arXiv:2506.13570, R. Moeckel, "Partially rigid motions in the planar three-body problem"** (read in full), 2025-06.
  Equal-mass planar three bodies: one constant distance implies relative equilibrium. States that for unequal masses or
  dimension > 2 "even the reduction to two unknowns was not feasible". Same Newton-polygon/Puiseux machinery as his Saari proof.
- **D. arXiv:2407.17812, R. Moeckel, "Partially rigid motions in the n-body problem"** (read in full), 2024-07. For n = 3, 4 in R^d:
  if all but one mutual distance is constant then all are. This is a different, much stronger hypothesis than constant I.
- **E. Zenodo 10.5281/zenodo.23306186, A. Ferudun, "Constant Normalized Area in the Planar Three-Body Problem"** (read: record abstract),
  2026-10-11, self-described "AI-assisted, self-audited, unrefereed". n = 3 only; constant area/I implies Lagrange homographic. Not Saari, not n = 4.
- **F. Zenodo 10.5281/zenodo.22148746, C. Edou Nze, "On the Finiteness of Relative Equilibria in Celestial Mechanics and Smale's 6th Problem"**
  (title/record only; the record page could not be fetched), 2026-08-28. Matches the phrase "Saari's conjecture" in full text; subject is Smale's 6th problem.
- **G. Machine-assisted activity next door** (snippets): Palomar 2026-10-02 "Uniqueness of four-body convex central configurations for all masses" and
  2026-10-27 "The optimal Hessian bound for convex four-body central configurations" (Lean-verified); Hexagon 2610.00550
  "Smale's sixth problem for five bodies in the plane, with a proof formalized in Lean", 2611.00485, 2611.00392, 2611.01283 (T. S. Tomar and others).
  Central configurations are being worked through by AI-assisted groups at a rate of several results per month; Saari has not been touched yet,
  but the same groups have exactly the toolchain (interval arithmetic + Lean) that a Saari attack would use. This is the main scoop risk.
- **H. arXiv:2603.18434, R. Montgomery, "Halfway between Heaven and Hell"** (read: relevant passage of the source), 2026-03. Poses the question
  "are there any other solutions besides the relative equilibria which stay on the virial hypersurface?" and states that Saari's conjecture is
  "proved for N = 3 by Moeckel". A leading expert treats N >= 4 as open in March 2026.
- **I. Older n = 4-adjacent results** (snippets): Lawson-Stoica, "Constant locked inertia tensor trajectories for simple mechanical systems with symmetry"
  (a *generalized* conjecture, with the whole inertia tensor constant, holds for spatial 3- and 4-body problems: stronger hypothesis);
  Diacu-Perez-Chavela-Santoprete (collinear n-body, any n); Roberts (counterexamples for other potentials; arXiv:0909.4904 gives a rhombus-based
  counterexample for a different potential); Schmah-Stoica (arXiv:math/0510012, "Saari's conjecture is true for generic vector fields"; the brief's "Schelin?" is this paper); arXiv:1306.1047, 1308.2376 (variational/elliptic-type special classes).

**Verdict on novelty.** Saari's conjecture for n = 4 is open in all three forms (planar equal masses; planar general masses; spatial).
Confidence about 90%: the residual 10% is (a) Hexagon full-text content behind the ORCID wall and (b) the possibility of an
un-indexed preprint from the central-configuration groups in G. No partial n = 4 result with positive masses and the plain
constant-I hypothesis was found, including for symmetric sub-problems.

## 2. Mathematics

### 2.1 Reduction: constant I implies constant U and K

With H = K - U = h and I = sum m_i|q_i|^2 = (1/M) sum_{i<j} m_i m_j r_ij^2 (M = total mass), the Lagrange-Jacobi identity is

    I'' = 4K - 2U = 2U + 4h.

If I(t) = c on an interval, then (solutions are analytic) I' = I'' = ... = 0, hence

    U = -2h =: u > 0,   K = u/2,   and   U^(k) = 0 for all k >= 1.

In addition the angular momentum is constant. In the plane, K = K_shape + omega^2/(2I), so a constant-I motion moves
on the shape sphere {I = c}/rotations = CP^{n-2} with *constant shape speed* kappa = u/2 - omega^2/(2c) >= 0 (Sundman), inside one level
set of U. The conjecture says kappa = 0. For n = 3 the shape sphere is S^2 and the level set of U is a curve, so the motion is a point moving
at constant speed along a known curve: this is why n = 3 is a one-degree-of-freedom question. For n = 4 the level set of U in CP^2 is three-dimensional.

I verified I'' = 4K - 2U, dH/dt = 0 and d|L|^2/dt = 0 symbolically in the reduced coordinates below (`scripts/exp_a.py`).

### 2.2 Algebraic formulation in mutual distances (Lagrange, Albouy-Chenciner)

Following Moeckel (arXiv:2407.17812, section 2, read in full; the same framework is used in his 2008 R^d Saari paper): with X, V the
d x n position/velocity matrices, B = X^T X, C = X^T V = G + R (symmetric + antisymmetric), D = V^T V restricted to the hyperplane
D* = {sum u_i = 0}. Standard coordinates, with e_ij = e_i - e_j:

    b_ij = r_ij^2,   g_ij = e_ij^T G e_ij = r_ij r_ij',   d_ij = |V_i - V_j|^2   (i<j),    rho_ij = e_in^T R e_jn   (i<j<n).

Newton's equations X'' = X A(r), A_ij = m_i / r_ij^3 (i != j), columns summing to zero, give the closed system

    b_ij'   = 2 g_ij
    g_ij'   = d_ij + (1/2) e_ij^T (B^ A + A^T B^) e_ij
    d_ij'   = e_ij^T (G^ A + A^T G^) e_ij + e_ij^T (A^T R^ - R^ A) e_ij
    rho_ij' = (1/2) e_in^T (B^ A - A^T B^) e_jn

(B^_ij = -b_ij/2 etc.). The right-hand sides are polynomial in g, d, rho and Laurent-polynomial in the r_ij. I checked this system
against direct numerical integration for (n, d) = (3,2), (3,3), (4,2), (4,3), (4,5) (`scripts/test_a.py`, agreement at finite-difference accuracy).
In these coordinates

    I = (1/M) sum m_i m_j r_ij^2,  I' = (2/M) sum m_i m_j g_ij,  K = (1/2M) sum m_i m_j d_ij,  U = sum m_i m_j / r_ij,
    U' = - sum m_i m_j g_ij / r_ij^3,

and every U^(k) is a polynomial in (g, d, rho) divided by a monomial in the r_ij. Rigid motion <=> equilibrium of this system <=> all r_ij constant.

Dimension count (number of standard coordinates, rank conditions for low ambient dimension, Casimirs):

| | coordinates (r, g, d, rho) | reduced phase space | constraints I, I', K, U + angular momentum | derivatives U', ..., U^(k) needed for a zero-dimensional system |
|---|---|---|---|---|
| n = 3, plane | 3+3+3+1 = 10 | 7 (Gram matrix of rank <= 2: codim 3) | 4 + 1 | k = 2 |
| n = 3, R^3 | 10 | 9 | 4 + 1 | k = 4 |
| n = 3, R^d, d >= 4 | 10 | 10 | 4 + 2 | k = 4 |
| n = 4, plane | 6+6+6+3 = 21 | 11 (6x6 Gram matrix of rank <= 2: codim 10) | 4 + 1 | k = 6 |
| n = 4, R^3 | 21 | 15 (rank <= 3: codim 6) | 4 + 1 | k = 10 |
| n = 4, R^d, d >= 6 | 21 | 21 | 4 + 3 | k = 14 |

The count for n = 3 in R^d (ten variables including the three distances) agrees with the only description of Moeckel's R^d paper that I could obtain (a search-engine summary of the preprint `Saari3BP6.pdf`
on his homepage, snippet only: the proof reduces to a system of equations in ten variables, including the three mutual distances, and shows
that these admit only finitely many values of the distances; it "would not be feasible without the use of computers").

### 2.3 How finiteness is proved for n = 3 (Moeckel), and why it suffices

*Why finiteness suffices.* Fix masses and the constants c, h, omega (c = 1 by scaling). A constant-I solution stays in the algebraic set
V = {I = c, I' = 0, K = u/2, U = u, angular-momentum invariants fixed, U^(k) = 0 for k <= k0}. If the projection of V to the space of
mutual distances is a finite set, the continuous functions r_ij(t) take values in a finite set, hence are constant, hence the motion is rigid.
The statement needed is therefore finiteness for *every* admissible parameter value (masses, h, omega), not for generic ones.

*How finiteness is proved (reconstruction; see the caveat in section 0).*
1. TAMS 2005 (plane): the problem is reduced to polynomial equations for the three mutual distances alone, with the masses and the
   constants of motion as parameters; BKK theory (Bernstein-Khovanskii-Kushnirenko) is applied: if a system had infinitely many solutions
   in the complex torus there would be a Puiseux-series curve of solutions whose leading exponent vector is an inner normal of the Minkowski
   sum of the Newton polytopes, and whose leading coefficients solve the "reduced system" (initial forms) for that face. One enumerates the
   faces of the Minkowski sum polytope by computer and shows that no reduced system has a solution with all coordinates non-zero,
   for all parameter values. My own re-derivation of the structure for the plane (section 3a): I = c and U = u cut a curve in the 3-dimensional
   space of triangles; I' = U' = 0 fix the direction of (r_12', r_13', r_23'); K = u/2 fixes its length; U'' = 0 is then one more equation in
   the distances only. So: three equations in three unknowns, parameters (m_1 : m_2 : m_3, u, omega).
2. DCDS-S 2008 (R^d): same idea in the ten Albouy-Chenciner variables, where relative equilibria of non-central "balanced" configurations
   exist for d >= 4 and the angular momentum has two invariants.
3. Moeckel's 2025 description of the method (arXiv:2506.13570, read in full, where he says it is "the same ideas used ... to prove Saari's conjecture"):
   compute the Newton polygons, take the Minkowski sum (there: 16,854 exponent points, a 14-gon, 7 relevant edges), discard the edges whose reduced
   systems have no torus solution (Groebner basis of the reduced system plus a normalisation), and for the surviving exponent vectors
   ((1,1), (1,0), (0,1) there) continue the Puiseux expansion to higher order, using the implicit function theorem or a second Newton-diagram step,
   until a contradiction appears. In that paper the polynomials had up to 4,450 terms and degree 105 in each of two variables; "the equations
   are too complicated for standard methods" (resultants, Groebner bases).

What I could verify by computation rather than by reading: the planar n = 3 system is zero-dimensional of degree 288 for random parameter values
(section 3a), consistent with a finite-check proof strategy.

### 2.4 The n = 4 analogue

*Variables.* Masses m_1..m_4 (3 ratios after scaling), 6 mutual distances r_ij, 6 + 6 + 3 velocity-type coordinates g_ij, d_ij, rho_ij;
constants c (= 1), u = -2h, omega.

*Planarity.* In mutual distances alone, planarity of the configuration is the Cayley-Menger determinant (degree 3 in the b_ij = r_ij^2,
degree 6 in the r_ij), and in R^3 nothing is needed for positions but the velocities are constrained. On the full reduced phase space the
condition is that the 6 x 6 Gram matrix of (x_1, x_2, x_3, v_1, v_2, v_3) (relative positions and velocities; entries linear in b, g, d, rho)
has rank <= 2 in the plane (all 3 x 3 minors: 210 distinct cubics, codimension 10) or rank <= 3 in space (4 x 4 minors, codimension 6).
A better planar formulation avoids minors: the Gram matrix is Hermitian of rank 1, i.e. use complex relative coordinates
(x_i, conj x_i, v_i, conj v_i) with one gauge condition; this gives 11 unknowns, plus 6 distances r_ij with 6 defining quadrics
r_ij^2 = (x_i - x_j)(conj x_i - conj x_j): **17 unknowns, 17 equations** (6 quadrics; I, I', K, U, L; U', ..., U^(6)).
Keeping g, d, rho as auxiliary unknowns so that the U^(k) stay sparse gives 32 unknowns and 32 equations.

*Number of derivatives.* Six (plane), ten (R^3), fourteen (R^d), by the table in 2.2. The numerical experiment in 3b found isolated
solutions of the 11-equation planar system with full-rank Jacobian, so six is right for generic parameters.

*Sizes, measured* (`scripts/exp_b1.py`, `exp_b1b.py`; numerator of U^(k) after clearing the monomial denominator, in the 21 standard coordinates):

| k | n = 3 equal masses: terms / degree | n = 4 equal masses: terms / total degree / degree in each r_ij | n = 4 symbolic masses: terms (monomials incl. masses) |
|---|---|---|---|
| 1 | 3 / 7 | 6 / 16 / 3 | 6 |
| 2 | 18 / 13 | 54 / 28 / 7 | 60 |
| 3 | 30 / 18 | 102 / 39 / 9 | 108 |
| 4 | 126 / 24 | 672 / 51 / 13 | 792 |
| 5 | 273 / 29 | 2,016 / 62 / 15 | 2,316 |
| 6 | 768 / 35 | 8,817 / 74 / 19 | 11,511 |
| 7 | | 28,665 / 85 / 21 | 38,451 |
| 8 | | 107,724 / 97 / 25 | 162,396 |
| 9 | | 348,558 / 108 / 27 | |
| 10 | | 1,145,313 / 120 / 31 | |

U^(k) has degree k in g, about k/2 in d and k/3 in rho; the denominator is prod r_ij^(2k+1). Growth is a factor ~3.3 per derivative
(k = 11 exhausted a 6 GB cap). So the planar system (k <= 6) is small as a set of equations; the spatial one (k <= 10) has a million-term
equation; the R^d one (k <= 14) would have ~10^8 terms.

*Expected number of solutions / tropical cases.* I did not obtain a mixed volume for n = 4 (the supports are too large for the tools
installed here in the time available). Anchors: n = 3 planar has 288 complex solutions in the ten standard coordinates for generic parameters
(measured). For n = 4, eliminating the six planar velocity unknowns for a fixed configuration from the nine equations of velocity-degree
(1, 1, 2, 1, 2, 3, 4, 5, 6) gives resultants of velocity-degree up to 2*2*3*4*5*6 = 1,440 with coefficients of degree up to ~70 in the distances,
i.e. polynomials in the distances of degree 10^4-10^5: these cannot be written down. So Moeckel's route "reduce to equations in the distances only,
then Newton polytopes" is closed, and the tropical analysis would have to be done on the un-eliminated system in 17-32 variables,
where the Newton polytope of U^(6) alone has thousands of vertices. The number of cones of the tropical prevariety is unknown; for comparison,
Hampton-Moeckel (4-body finiteness, 6 variables) and Hampton-Jensen (spatial 5-body finiteness, generic masses only) are the largest analyses
of this type completed, and both are far smaller.

*What is new and hard compared with n = 3.*
1. Six derivatives instead of two; a 3-dimensional level set of U instead of a curve; no reduction to the distances alone.
2. Parameters. Finiteness is needed for all values of (u, omega) and all masses: 2 parameters for equal masses, 5 for general masses
   (4 for n = 3). In BKK arguments each exceptional parameter stratum where a leading coefficient vanishes needs its own higher-order analysis;
   for the comparable 5-body finiteness problem this is exactly where "all masses" was lost and only "generic masses" was proved.
3. The relative equilibria are no longer explicit. For n = 3 they are the equilateral triangle and three Euler configurations. For n = 4
   they are finite in number (Hampton-Moeckel, between 32 and 8,472) but not known in closed form for general masses, and degenerate ones
   occur for special masses; the variety V contains them all and the proof has to isolate them.
4. Non-physical complex components (negative or complex "distances") must be excluded one by one in a BKK proof; their presence is the
   likely reason the symmetric sub-case in 3b was slow.
5. Spatial case: relative equilibria in R^3 are planar, but the competing motions are not; 15-dimensional reduced space, ten derivatives.
6. Equal masses versus all masses: equal masses removes 3 parameters and gives an S_4 symmetry and a complete, known list of central
   configurations (Albouy), but none of the difficulties 1, 4.

## 3. Feasibility experiments

All runs on one core.

### 3a. n = 3 (reproduction)

- `scripts/exp_a.py`: U', ..., U^(4) derived symbolically for general masses (3, 18, 30, 126 terms; degrees 7, 13, 18, 24). At the Lagrange
  equilateral relative equilibrium (masses 1, 2, 3.5) and at an Euler collinear one, I', I'' and U', ..., U^(4) all vanish to 1e-13.
  At a generic planar state normalised to I' = I'' = 0, U' = 17.4, U'' = 389, U''' = 7.8e3: constancy is violated at once.
- `scripts/exp_a2.py`: planar system {I = 1, I' = 0, U = u, K = u/2, |L|^2 = w^2, U' = 0, U'' = 0, 3 x 3 Gram minors} in the ten standard
  coordinates, r_ij != 0, random rational (u, w^2), over GF(32003) with Singular: **dimension 0, degree 288**, for masses (1,1,1) and (1,2,3),
  11 s each. (The same computation over Q did not finish in 2 minutes and was stopped.)
- `scripts/exp_b3.py` (n = 3 part): the same system solved numerically in 7 complex planar unknowns: 21 of 25 random starts converge, to 5 distinct
  distance configurations, all with non-singular Jacobian; U''' != 0 at all of them, so none is a constant-I solution.

### 3b. n = 4

- Sizes: table in 2.4.
- Full planar system, numerically (`scripts/exp_b3.py`): 11 complex unknowns, equations I, I', K, U, L, U', ..., U^(6) with U^(k) evaluated by
  Taylor series of the complexified flow. Equal masses, (u, omega) = (7, 1.3): 19 random starts in 506 s, 2 converged, both isolated
  (smallest/largest singular value of the Jacobian ~1e-5), both complex (no real configuration), U^(7) != 0 at both.
  Masses (1, 2, 3, 4), (u, omega) = (30, 3.1): 0 of 14 starts converged in 409 s.
  This supports "six derivatives give a zero-dimensional system" and shows how hard the system is even to solve numerically from random starts.
- Symmetric sub-case (`scripts/exp_b4.py`, `exp_b2.py`): bodies at +-z_1 (mass m) and +-z_2 (mass mu). This centrally symmetric
  ("parallelogram") configuration is an invariant submanifold of the planar problem with masses (m, m, mu, mu), has non-zero angular momentum,
  3 degrees of freedom after reduction, and exactly the dimension count of the planar three-body problem (10 standard coordinates
  r_12, r_34, p = r_13 = r_24, q = r_14 = r_23 with p^2 + q^2 = (r_12^2 + r_34^2)/2, etc.; two derivatives of U). I verified symbolically that
  the symmetric locus is invariant under the reduced equations. Result: **the Groebner basis did not terminate** in the time I could give it:
  Singular over GF(32003), degree-reverse-lexicographic order, > 6 minutes in standard coordinates and > 5 minutes in explicit complex coordinates
  (equations of degree up to 21); msolve > 100 s; versus 11 s for n = 3 in the same formulation. Saturating by (p - q)(p + q) did not help.
  I do not know whether the cause is a larger degree or a positive-dimensional non-physical component; a machine-hour with msolve or Magma would tell.
  The kite and isosceles-trapezoid sub-problems were not run: they are invariant only for zero angular momentum, where no relative equilibria exist.

### 3c. Numerical search for a counterexample

Objective: minimise std(I)/mean(I) over a time window, over planar initial conditions normalised to I = 1, I' = 0, I'' = 0, under a penalty
forcing the motion to be non-rigid (rms relative variation of the r_ij at least delta) and bounded (0.15 < r_ij < 4). Nelder-Mead from random
starts; numba Dormand-Prince integrator, tolerance 1e-10 (`scripts/exp_c2.py`, `exp_c3.py`, `exp_c4.py`). The three-body problem, where the
conjecture is a theorem, is the control.

| Run | starts | best std(I)/I at shape variation >= 0.1 |
|---|---|---|
| n = 3 equal masses, random starts, T = 20 (control) | 12 | 1.4e-3 (shape variation 0.099, r between 0.40 and 1.38) |
| n = 3 equal masses, perturbed Lagrange starts, T = 8 (control) | 34 | 9.5e-3 |
| n = 3 equal masses, small perturbations, T = 6 (control) | 41 | 7.6e-2 |
| n = 4 equal masses, random starts, T = 20 | 2 | no feasible optimum (0.29 with a near-collision) |
| n = 4 equal masses, perturbed square, T = 8 | 4 | no feasible optimum (0.31) |
| n = 4 equal masses, small perturbations of the square, T = 6 | 20 | no feasible optimum (0.20, r_min = 0.11) |
| n = 4, 2+2 hierarchy (two circular binaries of size eps on a circular orbit of size 1), no optimisation | - | eps = 0.3, 0.2, 0.1, 0.05: std(I)/I = 2.9e-2, 1.2e-2, 4.8e-3, 1.3e-3 with shape variation 0.11, 0.080, 0.041, 0.020 |

Reading:
- No counterexample candidate appeared: nothing for n = 4 came within two orders of magnitude of the control.
- The experiment is **not diagnostic**, for two reasons. First, the optimiser was weak for n = 4 (16 parameters, unstable square, few starts per
  minute), so the n = 4 rows mostly measure the optimiser. Second, and more fundamentally, the control shows that for n = 3, where no exact
  solution exists, non-rigid motions with I constant to 1e-3 are easy to find, and the hierarchical family shows that
  std(I)/(shape variation) tends to 0 like eps at the boundary of configuration space. There is no gap for a float search to detect:
  only a residual at the 1e-10 level, tracked by continuation to a certified solution, would mean anything.
- I therefore assign no weight to 3c either way. The prior that the conjecture is true for n = 4 rests on the n = 3 theorem, the collinear
  theorem and the Schmah-Stoica genericity result, not on this search.

## 4. Verdict

### (i) Planar n = 4, equal masses: NO-GO for the theorem; GO for a two-week probe with a hard gate

The theorem itself is not a weeks-scale target. The reasons are in 2.4: six derivatives, 17-32 unknowns, no reduction to the distances,
finiteness needed for all (u, omega), and the only person who has made this method work says in 2025 that it already fails for a simpler
question in the unequal-mass or spatial three-body problem. Nothing in the experiments contradicts that: the 3-degree-of-freedom symmetric
sub-case did not terminate here, and the full system resisted even numerical solution.

What is worth two weeks is a probe that produces one small theorem and one decision.

1. Days 1-3. Obtain Moeckel's TAMS 2005 and DCDS-S 2008 papers (hosts blocked in this session) and reproduce the planar n = 3 proof end to end:
   three equations in the distances, Newton polytopes and Minkowski sum (gfan / polymake), reduced systems (Singular / msolve). The degree-288
   computation in 3a is the starting point.
2. Days 3-10, **first rigorous milestone**: *Saari's conjecture for the centrally symmetric planar four-body problem with masses (m, m, mu, mu):
   a solution with q_2 = -q_1, q_4 = -q_3 and constant moment of inertia is a relative equilibrium.* It has the same dimension count as planar
   n = 3 (two derivatives of U, three shape variables), two parameters fewer than n = 3 once m = mu, and no prior result was found.
   Method: Moeckel's BKK/Puiseux argument transplanted; cross-check by Groebner bases at sampled rational parameters. Value: modest
   (a first non-collinear n = 4 case), but it forces the whole toolchain to exist.
3. Days 1-14 in parallel, the **gate** for going further with equal masses: (a) the degree of the full equal-mass planar system at one random rational
   (u, omega) over a prime field (msolve, 17 or 32 variables); (b) its tropical prevariety (gfan_tropicalintersection, or Jensen-Sommars-Verschelde
   DynamicPrevariety). Continue only if (a) terminates and (b) has at most a few thousand cones. If either fails, stop: the BKK route is dead for n = 4.
4. Only after the gate (months, not weeks): case analysis of every cone and parameter stratum; or the alternative certified-numerics route.
   For fixed u the real set {I = 1, U = u, K = u/2} is compact (U = u bounds every r_ij below by m^2/u, K bounds velocities), so an
   interval-arithmetic exclusion is conceivable: treat u and omega as free, cover the 6-dimensional real set
   {I = 1, I' = 0, 2K = U, U' = 0, U'' = 0} in the 11-dimensional planar reduced space, show that U^(3), ..., U^(8) have no common zero on it
   away from the relative equilibria, use Krawczyk tests at the known equal-mass relative equilibria, and give a separate asymptotic argument
   for u -> infinity (near collisions). Its cost is a covering of a 6-dimensional set with a 100,000-term test function, which I cannot
   bound better than 10^5-10^8 core-hours.

Software. Installed here by apt without problems: Singular 4.3.2, msolve 0.6.5, gfan 0.6.2. Available as apt candidates, not installed:
Macaulay2 1.22, PHCpack 2.4.90, polymake 4.11, 4ti2, PARI/GP, Maxima. On PyPI: passagemath-singular / -msolve / -gfan / -macaulay2 (10.8.15);
phcpy has no matching wheel; SageMath is not in apt. python-flint handled the derivative generation (million-term polynomials) well.

Compute. Steps 1-2: one core, < 64 GB. Step 3: msolve's linear-algebra phase scales roughly with the square of the number of solutions,
so a degree of 10^5 already needs ~100 GB and 10^6 is out of reach even with 1 TB; the tropical computation is mostly single-threaded and
memory-bound. The 1 TB / 100-core machine is adequate for the gate and irrelevant for steps 1-2.

Main risks. (1) Scoop: AI-assisted groups are clearing four- and five-body central-configuration problems with Lean-verified interval proofs at
several results per month (section 1, item G); Saari is an obvious next target for them, and the milestone in step 2 is small enough to be done by
anyone in days. (2) The complex variety may have positive-dimensional non-physical components for some parameters, in which case finiteness over C is
false and a real-algebraic argument is needed; BKK cannot give that. (3) The milestone may be judged a minor result. (4) The probe ends at the gate
with nothing beyond the milestone; I put the chance that the gate passes at about 20%.

### (ii) Planar n = 4, general masses: NO-GO

Everything in (i) plus three more parameters, no closed form for the relative equilibria, and degenerate central configurations at special masses.
The nearest precedent (five-body finiteness by the same tropical method) reached generic masses only, after years of work by the specialists.

### (iii) Spatial n = 4: NO-GO

Fifteen-dimensional reduced space, ten derivatives of U (a 1.1-million-term polynomial of degree 120 for equal masses, measured), rank-3 Gram
constraints of codimension 6. No experiment here suggests a way in.

### Decisive obstacle, in one sentence

For n = 3 the constant-I condition confines the shape to a curve and the proof is a finite check on three polynomials in three distances;
for n = 4 it confines the shape to a 3-dimensional set, the velocities cannot be eliminated, and a parameter-uniform finiteness proof in
17 or more variables is beyond what the BKK/Puiseux method has ever achieved.

## Addendum (2026-12-02): signed-in Hexagon search

A signed-in search of hexagonmath.org (owner's account, read-only) returned 0 results for: Saari,
Saari's conjecture, constant moment of inertia, relative equilibrium four-body, relative equilibria
n-body, parallelogram four-body, rhomboidal four-body, homographic, Chenciner. The site has no
full-text search even when signed in (title, abstract, identifier, contributor only), so signing in
adds nothing over the public search; a mention only in a paper's body would still be missed.
