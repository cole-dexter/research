# Scoping study: computer-assisted proof of linear stability of pipe (Hagen-Poiseuille) flow at all Reynolds numbers

Date: 2026-12-01. Units: pipe radius 1, U(r) = 1 - r^2 (centreline velocity 1), nu = 1/Re.
Modes exp(i(alpha z + n theta) + lambda t); "stable" means Re(lambda) < 0.
Code and raw outputs: `code/` (pipe.py, scan.py/.out/.json, extra.py/.out, cells.py/.out, arb_demo.py).
Source of Chen-Wei-Zhang (CWZ): `src_cwz/cwz.tex` (arXiv:1910.14245v1).

## VERDICT (short)

**NO-GO for the full theorem** as a computer-assisted project now. **Conditional GO for a bounded-Re
milestone** ("all modes decay for Re <= R1", R1 of order 300-2000), which appears to be new but is a
much weaker statement.

The decisive obstacle is not the compact region. It is that the analytic side does not close:

1. CWZ's theorem needs nu < c0 min(|alpha|,1), i.e. **alpha Re > 1/c0 and Re > 1/c0**. It says nothing
   about long waves alpha Re <= 1/c0 at *any* Reynolds number. For the infinite pipe (alpha in R) the
   uncovered set is therefore unbounded in Re, not a compact box.
2. c0 is not explicit. The proof is constructive (no compactness/contradiction arguments), but about 50
   pages of estimates use untracked constants "C", and the final step needs
   C^2 (nu^{3/8} + (nu/|alpha|)^{1/12}) < 1/2. The exponent 1/12 means that a combined constant C^2 ~ 100
   already forces alpha Re > 10^27. A validated computation cannot reach that (the boundary layer is
   (alpha Re)^{-1/3} wide and the cost grows faster than (alpha Re)^{4/3}).
3. A rigorous computation is realistic only up to alpha Re ~ 10^4 (perhaps 10^5). Closing the gap needs
   a new analytic paper: a high-(alpha Re) resolvent/Evans-function analysis with sharp explicit
   constants, plus a long-wave lemma uniform in Re. That is months of hard analysis with uncertain
   outcome, not a computation.

---

## PART 1 - Novelty

No proof (human, computer-assisted, formal or AI-generated) of linear stability for all Re was found.
The problem is still described as open in 2023-2025 sources.

| Check | Outcome |
|---|---|
| arXiv API, sorted by date | `"pipe Poiseuille" AND stability` (4 hits, newest relevant = CWZ 2019); `"Hagen-Poiseuille" AND "linear stability"` (5 hits, newest 2510.24915 and 2503.00012, neither a proof); `"pipe flow" AND "computer-assisted"` 0; `"pipe flow" AND "spectral stability"` 0; `"Poiseuille" AND "computer-assisted"` 0; `"Orr-Sommerfeld" AND (computer-assisted/validated/interval)` 0; `ti:pipe AND ti:stability AND cat:math.AP` 7 (nothing relevant after 2021); `"pipe Poiseuille" AND resolvent` 0; `Hagen-Poiseuille AND (Lean/formal proof/rigorous proof)` 0; `Couette AND computer-assisted` 0. A final batch of four extra phrasings was rate-limited (HTTP 429) and did not run. |
| Semantic Scholar: 49 papers citing CWZ | Mostly Couette / plane Poiseuille threshold papers. No pipe-flow follow-up proving more. Two physics-journal items (2024 "simple and rigorous method of modal and nonmodal analysis of HP flow"; 2026 "Generalization of Landau's criterion for HP flow instability") are not stability proofs (titles only checked). |
| hexagonmath.org (site search + arXiv-compatible API) | 0 hits for Poiseuille, Hagen-Poiseuille, Couette, Orr-Sommerfeld, "linear stability", hydrodynamic; search confirmed working (Navier-Stokes: 7 works, none relevant). |
| Zenodo API | Phrase and title queries: nothing relevant (0-1 unrelated hits). |
| palomar-registry.org (recent.json) | 0 occurrences of poiseuille / pipe / navier / reynolds / stokes. Only the "recent" feed was readable. |
| github.com/openai/math CONTENTS.md (raw file, 9262 lines, 730 manuscripts) | No Poiseuille / pipe flow / Couette / Orr-Sommerfeld / linear stability entry. Fluid entries are about universal computation in forced Navier-Stokes. |
| anthropics/formal-math, google-deepmind/formal-conjectures (GitHub code search) | 0 hits for Poiseuille and Orr-Sommerfeld ("pipe flow" hits are unrelated script files). |
| GitHub repository search (10 phrasings) | 0 repositories. |
| lefttosolve.com (home, /physics, /problems, /board) | No mention of Poiseuille, pipe flow, Couette, Reynolds, turbulence in the fetched HTML. The site is partly JavaScript-rendered, so this check is weak. |
| Web search (6 phrasings incl. 2026 / proof / Lean / AI) | Nothing. Dissenting or unrefereed claims only: Lam, arXiv:1411.6956 (claims all modes damped; not accepted as a proof); Chefranov & Chefranov (claim instability with non-normal-mode disturbances). |
| Wikipedia | "Hydrodynamic stability" and "List of unsolved problems in physics" (raw wikitext) contain no claim that pipe-flow linear stability is proved, and no pipe-flow entry. "Hagen-Poiseuille equation" has no stability statement. |
| Surveys / recent papers | Avila, Barkley, Hof, Annu. Rev. Fluid Mech. 55 (2023): HP flow "is stable to infinitesimal perturbations up to very high, and possibly infinite, Re" and "linearly stable, at least up to Re = 10^7 (Meseguer & Trefethen 2003)". arXiv:2510.24915 (Oct 2025): "linear stability analysis has not yet confirmed its instability". CWZ: "there remains a challenging mathematical problem for a rigorous proof of linear stability". |

Related known results:

- **Plane Couette**: Romanov (1973) proved linear stability for all Re. The Orr-Sommerfeld equation for a
  linear profile reduces to Airy's equation, so the dispersion relation is an explicit Airy-integral
  expression. Squire's theorem removes the spanwise wavenumber. Neither simplification exists for the
  pipe with n != 0.
- **Pipe, axisymmetric (n = 0)**: the equations decouple into two scalar problems (CWZ eq. 2.4); the
  meridional one is Couette-like. Herron, Stud. Appl. Math. 85 (1991) 269-286 treats HP flow among four
  wall-bounded flows and is cited in the literature as the rigorous axisymmetric result ("a rigorous
  proof of stability exists only for axisymmetric disturbances"); I could not read the full text. A
  "Herron 2017" paper could not be confirmed to exist. Gong-Guo (cited by CWZ) treat axisymmetric
  perturbations without swirl. CWZ Section 7 also covers n = 0, with the same restriction alpha Re > 1/c.
- **Pipe, all (alpha, n)**: only CWZ, restricted as in Part 2. No rigorous result for a bounded range
  such as "Re <= 2000, all alpha, n" was found; the only explicit all-mode result is energy stability
  (Joseph-Carmi, Re_E = 81.49).
- Computer-assisted precedents: Watanabe-Plum-Nakao (2009) and Lahmann-Plum (2004) prove *instability*
  at single parameter points of Orr-Sommerfeld problems (enclosing one eigenvalue). No precedent was
  found for excluding eigenvalues over a parameter continuum for a shear flow.

---

## PART 2 - What is proved and what remains

### 2.1 The CWZ theorem

Setting: pipe {r<1} x T_L, period L_z; operator L_nu on divergence-free L^2; m(nu) = sup Re(spectrum).

> **Theorem 1.1.** There exist c in (0,1) independent of nu and c0 in (0,1) independent of nu, L_z such
> that if 0 < nu (L_z + 1) <= c0, then m(nu) <= -c nu.

In the proof (Section 8) the hypothesis is used as **0 < nu < c0 min(|l|, 1)** for every axial wavenumber
l != 0 (l = alpha). So:

- all n in Z are covered, and all l with |l| >= nu/c0;
- "high Reynolds number regime" means Re > 1/c0 **and** alpha Re > 1/c0;
- for l != 0 they get the better bound Re(s) <= -c (nu |l|)^{1/2} when n != 0 (enhanced dissipation);
  l = 0 is a two-line energy argument;
- c0 and c are **not explicit**. No number is given anywhere.

For the infinite pipe this is a statement about the region {alpha Re > K0, Re > K0}, K0 = 1/c0, only.

### 2.2 Structure of the proof

1. **New formulation** (Section 2). W = r u_r, U = x_perp . Laplacian(u). With lambda = s/(i l) + 1:

       -nu (2 D U - D1* W1) + i l (lambda - r^2) U = 0
       -nu D1 U + i l (lambda - r^2) W1 + 4 i n^2 l W / (n^2 + r^2 l^2) = 0
       W1 = D1 W,   W(1) = W'(1) = 0,   W1(1) = U(1),   W(0) = U(0) = 0

   D = d_rr + d_r/r - n^2/r^2 - l^2, D1 = D - 2 r l^2/(n^2 + r^2 l^2) d_r, and D^2 = D1* D1.
   I verified this formulation numerically: its spectrum agrees with a primitive-variable discretisation
   to 1e-10 (Part 3).
2. **Resolvent estimates with artificial boundary conditions** W = W1 = U = 0 at r = 1 (Section 4,
   Prop. 4.1/4.2): (|nu n l|^{1/2} + |nu lambda l^2|^{1/3} + |l lambda_i|) ||(W1,U)|| <= C ||F||, valid
   for l lambda_i <= c1 |nu n l|^{1/2}. Cases: lambda <= 0 and lambda > 1 by an energy identity plus a
   coercivity lemma; lambda in (0,1] (critical layer at r0 = sqrt(lambda), width
   delta = (nu/|l r0|)^{1/3}) in six steps with a cutoff around the critical layer; complex lambda by
   perturbation from the real case.
3. **Boundary corrector** (Sections 5-6). Solve the "approximate elliptic system"
   -nu D1 U + i l (lambda - r^2) U = 0, U(1) = 1, D1 W = U, and show |W_a'(1)| >= 1/(C A),
   A = |l(lambda-1)/nu|^{1/2} + |l/nu|^{1/3} + |l| + |n|. This uses a constant-coefficient comparison
   and, near lambda = 1, an **Airy approximation** at the wall (Appendix 9.6; A0(z) = integral of Ai,
   bounds on A0'/A0 in a half-plane Im z <= delta0).
4. **Conclusion**: an eigenfunction either has zero boundary data (excluded by step 2) or, after
   normalising, differs from the corrector by an error W_e with
   |W_e'(1)| <= C (nu^{3/8} + |nu/l|^{1/12}) / A. Then |W'(1)| >= (1/C - C(nu^{3/8} + |nu/l|^{1/12}))/A > 0
   "by taking nu small enough", contradicting W'(1) = 0.
5. **Singularity at r = 0**: handled by weighted norms (measure r dr), Hardy-type inequalities
   (Appendix 9.1), bounds on modified-Bessel-type "harmonic functions" (9.3) and Dirichlet conditions
   U(0) = W(0) = 0. It causes no loss of explicitness in principle.

### 2.3 Non-explicit constants and how hard each is

| Constant | Where | Nature | Difficulty to make explicit |
|---|---|---|---|
| Hardy / interpolation / Sobolev constants | App. 9.1-9.5 | elementary inequalities | Easy (days), but each enters many times |
| delta0, c in Airy Lemma 9.9 (Re A0'/A0 <= min(-1/3, -c(1+|z|^{1/2}))) | App. 9.6, imported from the Couette paper [CLWZ] | existence by asymptotics | Moderate: verifiable with Arb on a compact set plus explicit Airy asymptotics |
| c2 (critical-layer smallness: delta/r0 <= c2, |delta l| <= c2, "C c2 <= 1/2") | Sec. 4.3-4.5 | absorbs errors in a six-step bootstrap | Hard: the C here is a product of about 10-20 untracked constants |
| C in Prop. 4.1, then c1 = 1/(2C) | Sec. 4.4 | depends on negative powers of c2 | Hard, and the result will be large |
| c3, c4, c4', c5 (corrector lower bound, case splits) | Sec. 5 | "C c3 <= 1/2", L = |2l/nu|^{1/3} >= 2C^2 | Moderate |
| **c6 (final)**: C_res C_cor (nu^{3/8} + (nu/|l|)^{1/12}) < 1/2 | Prop. 6.1 | product of the two main constants, raised to the 12th power | **Fatal as it stands**: c0 <= (2 C_res C_cor)^{-12} |
| c7, c8, c9 (n = 0) | Sec. 7 | same pattern; c8^{1/2} <= delta0 | Moderate |

Chain: c2 -> C_res(c2) -> c1 -> C_cor -> c0 ~ (2 C_res C_cor)^{-12}. Even an optimistic
C_res C_cor = 50 gives K0 = 1/c0 = 10^24; a realistic tracked value (10^3-10^5) gives 10^40-10^64.
Tracking constants is a mechanical job of a few weeks, but the output is useless for closing the gap.
What is needed is a re-proof with different error terms (replace the 1/12-power loss by an O(1)
quantity checked numerically, or by Olver-type explicit WKB/Airy error bounds), aiming at K0 <= 10^4.
I judge that a research project in its own right.

### 2.4 Complementary regions

**(i) Small Re: energy stability.** Re(lambda)||u||^2 = 2 Re <r u_r, u_z> - (1/Re)||grad u||^2. My
discretised Euler-Lagrange problem gives Re_E = 81.52 at alpha = 1.08, n = 1 (N = 61; Joseph-Carmi:
81.49), and 180.6 (n=0), 91.0 (n=2), 110.2 (n=3). Joseph-Carmi's number is itself a numerical
eigenvalue; a rigorous version needs a validated self-adjoint eigenvalue bound (easy, variational).
Without any computation, the estimate below gives stability for Re < j_{0,1}^2 = 5.78.

**(ii) Large |alpha| or |n| at fixed Re (derived here).** For an eigenmode with wavenumbers (alpha, n):

- |2 <r u_r, u_z>| <= 2 ||u_r|| ||u_z|| <= ||u||^2 since r <= 1.
- Cartesian components of u carry angular wavenumbers n-1, n, n+1 and vanish at r = 1, so
  ||grad u||^2 >= (j_{m,1}^2 + alpha^2) ||u||^2 with m = max(|n|-1, 0), and j_{m,1}^2 > m(m+2).

Hence

    Re(lambda) <= 1 - (j_{max(|n|-1,0),1}^2 + alpha^2)/Re,

so **every mode with alpha^2 + n^2 >= Re + 1 is stable**. Taking imaginary parts, with 0 <= U <= 1:
**-alpha - 1 <= Im(lambda) <= 1** (alpha > 0). Unstable eigenvalues, if any, lie in the box
0 <= Re(lambda) <= 1 - (5.78 + alpha^2)/Re, -alpha-1 <= Im(lambda) <= 1. This is the a-priori contour
for an argument-principle count. Note the box has size O(1) even when alpha -> 0, where the true
spectrum has size O(1/Re): in scaled variables the contour grows like Re.

**(iii) What remains.** With K0 = 1/c0 from an explicit CWZ-type theorem:

- R_a = {81.5 <= Re <= K0, 0 < alpha <= sqrt(Re+1), |n| <= sqrt(Re+1)}: compact.
- R_b = {Re > K0, 0 < alpha Re <= K0, n^2 <= Re + 1}: **not compact** (Re unbounded, n unbounded).
  In scaled variables k = alpha Re, sigma = Re lambda, u_z -> Re u_z, p -> p/Re the equations depend on
  (k, n, eps = 1/Re^2) and are regular as eps -> 0, so R_b becomes compact in (k, eps) *provided* two
  lemmas are proved analytically: (L1) a bound on unstable sigma depending on (k, n) only, uniform in
  Re; (L2) stability for |n| >= n0(k), uniform in Re. The energy method gives neither (the pressure term
  does not vanish in the scaled inner product). CWZ's resolvent estimates would, if made explicit.
- alpha = 0 is explicit: sigma = -j_{0,1}^2 = -5.78 (flux mode), -14.68, ...

---

## PART 3 - Feasibility of the compact part

### 3.1 The ODE eigenvalue problem

Primitive variables, a(r) = lambda + i alpha (1 - r^2), Ds = d_rr + d_r/r - n^2/r^2 - alpha^2:

    a u_r  = -p'            + nu (Ds u_r  - u_r/r^2  - 2 i n u_th/r^2)
    a u_th = -i n p / r     + nu (Ds u_th - u_th/r^2 + 2 i n u_r/r^2)
    a u_z  = 2 r u_r - i alpha p + nu Ds u_z
    0 = u_r' + u_r/r + i n u_th/r + i alpha u_z,        u = 0 at r = 1.

First-order form in y = (u_r, u_th, u_z, u_th', u_z', p) (order 6), using continuity to eliminate u_r':

    u_r' = -u_r/r - i n u_th/r - i alpha u_z
    p'   = -a u_r + nu ( -(n^2/r^2 + alpha^2) u_r - i n u_th/r^2 - i n u_th'/r - i alpha u_z' )

Regularity at r = 0: u_r +/- i u_th ~ r^{|n -/+ 1|}, u_z, p ~ r^{|n|}, each times an even power series.
r = 0 is a regular singular point and the only finite singularity; the coefficients are polynomial in r,
so the three regular solutions are **entire** in r and jointly analytic in (lambda, alpha, nu).
Evans function: D(lambda; alpha, n, Re) = det[u^(1)(1), u^(2)(1), u^(3)(1)] (3x3).

### 3.2 Numerical experiments

Method: Chebyshev collocation on (0,1] with parity folding (even number of nodes on [-1,1], no node at
r = 0), generalised eigenproblem. Two independent formulations (primitive variables; CWZ's (W,U)).

Validation against Meseguer-Trefethen (alpha = 1, Re = 3000): n = 0: -0.0519731113 - 0.9483602221i
(MT: -0.0519731112828); n = 1: -0.0412756447 - 0.9114655676i. Both formulations agree to 1e-10 at
N = 81. Converged at Re = 1e6 with N = 321 (primitive variables; the 4th-order (W,U) form loses about
3 digits there).

Least stable eigenvalue, maximised over n in {0,1,2,3,4,6,10} and alpha in [0.1/Re, min(2 sqrt(Re), 30)]
(alpha <= 10 for Re = 1e6). n = 1 is the least stable at every sampled alpha:

| Re | sup over (alpha != 0, n) of Re(lambda) | attained at | growth at alpha = 1, n = 1 |
|---|---|---|---|
| 1e2 | -1.2806e-1 (= -12.806/Re) | alpha = 0.515, n = 1 | -1.471e-1 |
| 1e3 | -1.28400e-2 (= -12.840/Re) | alpha = 0.0500, n = 1 | -7.086e-2 |
| 1e4 | -1.28406e-3 | alpha = 5.00e-3, n = 1 | -2.270e-2 |
| 1e5 | -1.2841e-4 (value at alpha Re = 50; optimiser run at the other Re) | alpha = 5.0e-4, n = 1 | -7.202e-3 |
| 1e6 | -1.28406e-5 | alpha = 5.00e-5, n = 1 | -2.280e-3 |

Scaling:

- **sup Re(lambda) = -12.8406/Re, at alpha Re = 50.0, n = 1**, independent of Re for Re >= 1e3. This is
  a long-wave mode. The long-wave curve sigma(k) = Re max Re(lambda) is universal: for n = 1 it runs
  -14.68 (k -> 0, = -j_{1,1}^2), -14.35 (k=10), -12.84 (k=50), -15.8 (k=100), -72.0 (k=1e3), -228 (k=1e4).
  Other n at k -> 0: -14.68 (n=0), -26.37 (n=2), -40.71 (n=3), -76.94 (n=5).
- Fixed alpha = 1: Re(lambda) ~ -2.28 Re^{-1/2} for n = 1 (centre mode); n = 0: -2.83e-3 at Re = 1e6.
  At fixed Re the decay rate increases with alpha.
- alpha = 0 exactly: -5.78/Re (n = 0 flux mode), analytic.

So the absolute margin is ~12.8/Re, but it sits in the long-wave regime where, in scaled variables, it
is an O(1) margin (12.84 against a spectrum of the same size). The margin is not the bottleneck.

### 3.3 Rigorous method and cost

**Evaluation of D.** Because the regular solutions are entire in r, D can be computed from the power
series at r = 0 evaluated at r = 1, with a geometric tail bound; no stepping, no stiffness in the usual
sense. Measured on CWZ's scalar model equation (same structure):

| k = alpha Re | terms | cancellation (bits) | Arb time, point evaluation |
|---|---|---|---|
| 1e3 | ~390 | ~20 | 1 ms (128 bit) |
| 1e4 | ~590 | ~70 | 2 ms (256 bit) |
| 1e5 | ~980 | ~235 | 5 ms (512 bit) |
| 1e6 | ~1860 | ~760 | 17 ms (2048 bit) |
| 1e7 | ~4000 | ~1270 | - |

Cancellation grows like ~0.75 sqrt(k) bits: precision is affordable to k ~ 1e7, hopeless at 1e12+.

**The real difficulty is parameter boxes.** Naive ball arithmetic inflates exponentially (Arb demo:
at k = 1e3 a box of radius 1e-12 in lambda gives an enclosure of radius 0.2 on a value of 1e3; at
k = 1e4 a radius of 1e-30 gives 4e7 on 2e13). A certificate therefore needs point evaluations of
Taylor jets in (lambda, alpha, nu) with a Cauchy/majorant remainder bound, or validated multiple
shooting / Chebyshev-in-r with compound matrices. Either is real software work (2-4 weeks).

**Cell count.** Heuristic: contour cells ~ integral of |ds|/dist(s, spectrum); alpha-cells ~ 1/margin;
Re-cells ~ a few per e-fold. From the computed spectra (`cells.out`, 9 sampled n, nearest-eigenvalue
variant / log-derivative variant):

- fixed Re = 2000: ~9e3 / 1.8e5 (s, alpha)-cells; fixed Re = 1e4: ~4e4 / 1.2e6.
- Including all n (x3-4), the Re direction (x10-30) and a safety factor for enclosure overestimation
  (x10-100 per the usual experience, the dominant uncertainty):
  **Re <= 2000: 1e6-1e9 evaluations; Re <= 1e4: 1e7-1e10.** Growth is roughly Re_max^{1.5}.
- At ~0.1 s per jet evaluation: Re <= 500: ~1e1-1e3 core-hours; Re <= 2000: ~1e2-1e4;
  Re <= 1e4: ~1e3-1e5. These are order-of-magnitude estimates from a heuristic, not measurements.

**As a function of the analytic threshold K0 (on alpha Re) and Re0:** region R_a costs roughly as above
with Re_max = K0. Region R_b needs cells ~ K0^{4/3} x (eps-cells) x safety, with per-evaluation cost
growing like sqrt(K0) terms x sqrt(K0) bits:

| K0 | evaluations | core-hours (rough) |
|---|---|---|
| 1e4 | 1e7-1e9 | 1e3-1e5 |
| 1e5 | 1e8-1e11 | 1e5-1e8 |
| 1e6 | 1e10-1e12 | 1e7-1e10 |
| >= 1e12 | - | impossible |

If K0 cannot be brought to <= 1e4-1e5 the computation cannot meet the analysis, and the full theorem
is out of reach by this route. CWZ as written would give K0 >= 1e24 even with optimistic constants (2.3).

---

## PART 4 - Verdict and plan

**Full theorem: NO-GO now.** Reasons, in order:

1. The analytic threshold is on alpha Re, is non-explicit, and is astronomically large if made explicit
   along the published proof (12th-power loss).
2. The long-wave region alpha Re <= K0, Re -> infinity is not covered by any existing theorem and needs
   two new uniform lemmas (L1, L2) before it is even a compact computation.
3. Validated numerics is realistic to alpha Re ~ 1e4, at 1e3-1e5 core-hours, far beyond 2 cores.

**What would change the verdict:** an explicit high-(alpha Re) theorem with K0 <= 1e4, uniform in n and
Re. A plausible route is to keep CWZ's formulation and steps 1-3 but replace the final perturbative step
by a direct, numerically certified lower bound on |W'(1)| for the true boundary corrector in scaled
variables. I would not start this without an analyst who knows the CWZ machinery.

**Bounded-Re milestone: conditional GO.** Statement: "For all Re <= R1, all alpha in R, all n in Z, every
eigenmode of linearised pipe Poiseuille flow decays." No such rigorous result was found beyond energy
stability (Re < 81.5), so any R1 > 81.5 appears new; the value is modest (numerically certain since
1968-2003) and it does not approach the open problem, where the difficulty is Re -> infinity.

Staged plan:

| Stage | Content | Compute | Time |
|---|---|---|---|
| 0 | Rigorous energy bound: validated Re_E >= 81.4 (self-adjoint problem) and the explicit lemma of 2.4(ii) | minutes | 2-3 days |
| 1 | Validated Evans function: power series at r = 0 for the 6th-order system (all n), tail bounds, Taylor jets in (lambda, alpha, nu), argument principle on the a-priori box; alpha -> 0 handled by including alpha = 0 in a box | - | 1-2 weeks of coding and testing |
| 2 | **First theorem: Re <= 300-500** (all alpha, n) | ~1e1-1e3 core-hours; days to weeks on 2 cores | within the 1-2 week horizon only at the low end |
| 3 | Re <= 2000 | 1e2-1e4 core-hours: needs a cluster | weeks |
| 4 | Re <= 1e4 | 1e3-1e5 core-hours | months |

Main risks: (a) enclosure overestimation makes the cell count 10-100x worse than estimated (the
estimates above already span that range); (b) being scooped on a result whose novelty rests on "nobody
bothered"; (c) Herron-type n = 0 results or an unnoticed paper already giving an explicit bounded-Re
statement - the search found none, but lefttosolve.com, Palomar (recent feed only) and four arXiv
phrasings were only partly checked; (d) the milestone does not shorten the path to the full theorem
unless the analytic K0 problem is solved separately.
