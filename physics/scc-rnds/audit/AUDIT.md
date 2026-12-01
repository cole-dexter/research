# Adversarial audit of Zenodo 10.5281/zenodo.24285821

"A certified spectral gap and the failure of strong cosmic censorship for linear waves on an
explicit Reissner-Nordstrom-de Sitter black hole" (Neko2333OWO, 16 Nov 2026, AI-produced).

Audit date 2026-12-01. Everything below was produced in this session; all files are under
`/home/user/research/physics/scc-rnds/audit/`. The machine was shared with unrelated jobs, so
wall times are upper bounds. At most two cores were used (pinned with `taskset`).

Legend used throughout: **[R]** verified rigorously here (ball arithmetic, my own code unless
stated), **[N]** verified numerically (non-rigorous), **[P]** reproduced with the paper's own code,
**[READ]** only read and checked by hand.

---------------------------------------------------------------------------------------------

## 0. Verdict (summary)

**No error found. Theorem A(a) is independently confirmed on the whole compact part for l <= 9 by a
different rigorous method and independent code; the non-compact parts were replayed, re-derived by
hand and tested numerically, but not independently re-proved.** Classification:

* **CORRECT (independently, rigorously re-verified):** set-up; no zero of D_l in
  `[0,R_l] x [-(3/5)kappa_-, 0]` for l = 0..9 except the simple zero at 0 for l = 0 (item 4).
* **CORRECT as far as checked, but resting on the authors' certificate programs (replayed, not
  re-implemented):** high-frequency rays (l <= 39) and all uniform certificates for l >= 10.
  The mathematics around them (Hermite identity, endpoint decay, continuation lemma, the
  `A + h B1 + h^2 C` reduction, coverage table) was re-derived by hand and is sound; conclusions were
  cross-checked rigorously for l = 10, 40, 100 on compact rectangles with my own code (4.3).
* **Application of Hintz-Vasy:** matches the source text (Theorem 1.1, Prop. 2.17, Thm 2.24);
  hypotheses are exactly what Theorem A(a) + Lemma 2.3 provide.
* Residual risk: (i) common-mode dependence on Arb (my check uses Arb too); (ii) the uniform
  l >= 10 programs (bent family, mode C, layer, mode B) have not been re-implemented by me;
  (iii) no human/formal line-by-line check of ~2000 lines of certificate code.

Details and evidence follow.

---------------------------------------------------------------------------------------------

## 1. Set-up check  (`code/setup.py`, `code/derive.py`)  **[R: exact rational/symbolic]**

From `F(r) = 1 - 2M/r + Q^2/r^2 - Lambda r^2/3` with roots 19/20, 1, 2 (sympy, exact):

| quantity | recomputed | paper |
|---|---|---|
| M | 6903/8602 | same |
| Q^2 | 3002/4301 | same |
| Lambda | 1200/4301 | same |
| fourth root r_0 | -79/20 (`Delta = -(r-2)(r-1)(20r-19)(20r+79)/4301`) | same |
| kappa_- = \|F'(r_-)\|/2 | 20580/1552661 = 0.0132546641 | same |
| kappa_+ | 9/782 = 0.0115089514 = 0.868294 kappa_- | same |
| kappa_c | 147/2024 = 0.0726284585 = 5.479464 kappa_- | same |
| photon sphere r_P | 1.43398275553775 (other root 0.97348 < r_+) | same |
| Omega = sqrt(V_0(r_P)) | 0.118652053484 = 8.95172089 kappa_- | consistent |
| Lyapunov lambda, gamma_0 = lambda/2 | lambda = 0.0672386703; gamma_0/kappa_- = 2.5364154780844765324 | same (20 digits) |

* F > 0 on (0, r_-) and (r_+, r_c), three simple positive roots, Q != 0: "non-degenerate" in the
  sense of Hintz-Vasy (sect. 2.1 of arXiv:1512.08004).
* Radial equation. `Box u = 0`, `u = e^{-i omega t} R(r) Y_lm` gives
  `(Delta R')' + (omega^2 r^4/Delta - l(l+1)) R = 0`, `Delta = r^2 F`  (= paper (1.3)).
  With `psi = r R`, `dx/dr = 1/F`: `psi_xx = (V - omega^2) psi`, `V = F (l(l+1)/r^2 + F'/r)` (= (2.1)).
  `V_0' = -2 (r^2 - 3 M r + 2 Q^2)/r^5` checked symbolically (Lambda cancels).
* Frobenius exponents: at r_+ they are `-+ i omega/(2 kappa_+)`, at r_c `-+ i omega/(2 kappa_c)`
  in the variables (r - r_+), (r_c - r). Outgoing = `(r-r_+)^{-i omega/2kappa_+}` (i.e. `e^{-i omega(t+x)}`)
  and `(r_c-r)^{-i omega/2kappa_c}` (i.e. `e^{-i omega(t-x)}`), each times an analytic nonvanishing factor.
  Agrees with the paper.
* QNM in the sense of Hintz-Vasy: a pole `sigma` of the meromorphic inverse of the Mellin-transformed
  normal operator of the forward problem on `Omega_23 = [r_+-2delta, r_c+2delta] x S^2`, on spaces of
  regularity above the radial-point threshold `1/2 - Im sigma/kappa_h`; equivalently a mode
  `e^{-i sigma t_*} v(r) Y` with `v` smooth across both future horizons. Time dependence
  `e^{-i sigma t_*}`, decaying modes have `Im sigma < 0`, no rescaling of time (HV's `kappa_j = 1/beta_j =
  |mu'(r_j)|/2`). For `Im sigma > -min(kappa_+, kappa_c)` this is the same as `D_l(sigma) = 0` for some l,
  with `D_l` the Wronskian of the two exponent-0 Frobenius solutions (normalisation `y(r_h)=1` is
  possible because the recursion divisors `n(n - i sigma/kappa_h)` do not vanish there).
* **Strip that must be mode-free:** `{ -(3/5) kappa_- <= Im omega }` minus `{0}`, all l >= 0, with 0
  a simple zero for l = 0 only. `(3/5) kappa_- = 0.00795280 < kappa_+ = 0.01150895 = min(kappa_+, kappa_c)`;
  margin `kappa_+ - alpha_0 = 0.00355615` (paper: 0.00355615...). So the simple Wronskian
  characterisation is valid on the closed target strip. **Yes.**
* I re-derived (symbolically, `derive.py` prints 0) the polynomial ODE for `y = R/P`,
  `P = (r-1)^{-i omega/2kappa_+} (2-r)^{-i omega/2kappa_c}`, `omega = kappa_- w`:
  `Delta qt y'' + (Delta' - 2 i w T1) qt y' + (w^2 U - (i w T1' + L) qt) y = 0`,
  `qt = (r - r_-)(r - r_0)`, `T1 = Delta (a_+/(r-1) + a_c/(r-2))`, `a_h = kappa_-/(2 kappa_h)`,
  `U = (kappa_-^2 r^4 - T1^2) qt / Delta` (polynomials; stored in `code/polys.json`).

## 2. Independent non-rigorous spectrum  **[N]** (and partly **[R]**, see 4.3)

Code: `code/rig.py` (own Frobenius + Taylor-step evaluation of the Wronskian with value and
omega-derivative, Arb at 400-2000 bits used as high-precision arithmetic), `code/spectrum.py`
(Chebyshev collocation quadratic eigenproblem, double precision, + Newton), `code/spectrum2.py`
(imaginary-axis sign scan + Newton from the WKB guess). Units `w = omega/kappa_-`.

Purely imaginary modes (sign scan of the pole-removed real Wronskian on `w = -i t`, then Newton;
l = 0, 1 scanned for t <= 6, l = 2..12 for t <= 3.6):

| l | purely imaginary QNMs, w = omega/kappa_- |
|---|---|
| 0 | 0 (exact), **-0.899650971 i**, -1.811922225 i, -2.747316223 i, -3.731126219 i, -4.793798838 i, -5.851002282 i |
| 1 | -2.451165488 i, -3.391751307 i, -4.335752572 i, -5.283044660 i |
| 2..12 | none with t <= 3.6 |

Photon-sphere family (Newton from the WKB guess; converged to |dw| < 1e-20):

| l | n = 0 | n = 1 | WKB `8.9517(l+1/2) - 2.5364 i` |
|---|---|---|---|
| 0 | no mode near the guess; nearest complex mode found: 1.600407862 - 4.685108865 i | | 4.476 - 2.536 i |
| 1 | 12.476781394 - 2.565987631 i | 11.971855792 - 7.828767762 i | 13.428 |
| 2 | 21.823417556 - 2.546020534 i | 21.541738901 - 7.679366044 i | 22.379 |
| 3 | 30.936623541 - 2.541183255 i | 30.739075473 - 7.643995035 i | 31.331 |
| 4 | 39.976821662 - 2.539267534 i | 39.824296189 - 7.630024844 i | 40.283 |
| 5 | 48.984506424 - 2.538313938 i | 48.860170047 - 7.623075655 i | 49.234 |
| 6 | 57.974847880 - 2.537770324 i | 57.869860675 - 7.619115151 i | 58.186 |
| 7 | 66.954836836 - 2.537431049 i | 66.863967183 - 7.616643643 i | 67.138 |
| 8 | 75.928148137 - 2.537205073 i | 75.848039116 - 7.614997584 i | 76.090 |
| 9 | 84.896899936 - 2.537046990 i | 84.825267310 - 7.613846107 i | 85.041 |
| 10 | 93.862399600 - 2.536932071 i | 93.797617980 - 7.613009062 i | 93.993 |
| 11, 12 | Newton not run to convergence (my point evaluator needs > 2500 bits there); WKB: 102.94 - 2.537 i, 111.90 - 2.537 i | | |

Cross-checks: (a) double-precision Chebyshev collocation (N = 100 vs 130/140) independently gives
0, -0.89965 i, -1.81192 i (l = 0) and -2.45117 i, 12.47678 - 2.56599 i, -3.39175 i (l = 1); for
l >= 2 its spectrum is polluted by spurious eigenvalues and only the n = 0 photon-sphere mode of
l = 2, 3, 4 is resolved (agrees). (b) The rigorous counts of 4.2/4.3 show that the lists above are
*complete* in `Im w >= -1`, `0 <= Re w <= R_l` for l <= 10: exactly the two l = 0 zeros 0 and
-0.8997 i, nothing else. The region `-1 > Im w` (photon-sphere overtones etc.) is only covered
non-rigorously and only near the listed modes.

Large-l photon-sphere prediction: `omega ~ Omega (l + 1/2) - i (n + 1/2) lambda`, i.e.
`w ~ 8.9517 (l + 1/2) - 2.5364 (2n+1) i`. So `Im omega -> -2.536 kappa_-` for the dominant family,
a factor 4.2 below the claimed gap line.

Conclusion of item 2: **no mode violates the claim.** The least damped nonzero mode found is the
purely imaginary l = 0 mode `-0.899650970636 i kappa_-` (paper: "near -0.8997 i kappa_-"); the l = 1
photon-sphere mode is `(12.476781393573 - 2.565987631145 i) kappa_-` (paper: `12.476781 - 2.565988 i`).
The true gap is therefore `beta ~ 0.8997`, as the paper says; 0.6 is a deliberately weak bound.

## 3. Replay of the paper's certificates  **[P]**

* `python3 check.py` : `PASS: manifest (306 files)`.
* `certificates/replay_all.sh` (copied to `audit/replay_work/`, pinned to 2 cores; log
  `replay_work/replay_stdout.log`): all ten record files `IDENTICAL`, `INTERFACES ALL PASS`,
  `ALL RECORDS REPRODUCED`, 45 sampled discs + Rouche disc re-certified, `REPLAY OK`, exit 0.
  **Wall time 516 s on 2 cores** (paper: ~6 min on 4 cores).
* Full disc replay (`code/replay_ld_all.py`, the paper's `ld_run.certify_disc` on all records):
  **415/415 discs re-certified, 0 failures, 2593 s on one (shared) core**
  (`replay_work/replay_ld_all.log`).
* Notes. (i) `modeC.log` contains 6 `FAIL` lines and `mbL.log` says `L SOME FAIL`. These are not
  defects: the mode-C driver walks down in y until three consecutive cells fail and the failing
  cells (y < 0.01736 left, y < 0.0598 right) are below the dispatch thresholds 7/400 and 3/50 and
  are not claimed; the failing mode-B boxes are exactly those redone by `cert_modeB_refine.py`
  (`refine ALL PASS`). The interface check confirms the hand-overs.
  (ii) Replay only shows reproducibility, not correctness of the programs.
* Independent exact-rational re-check of the disc cover (`code/cover_check.py`, my code): for each
  l <= 9 every responsible rectangle lies in its disc and the rectangles tile
  `[0,R_l] x [-3/5,0]` with no hole (l = 0: together with the Rouche disc); 415 discs. **[R]**

## 4. Independent rigorous re-check of the compact part  **[R]**

### 4.1 Method (deliberately different from the paper's disc cover)

Code: `code/rig.py` (stations, exact rational Taylor shifts), `code/tm.py` (Taylor models),
`code/argp.py` (driver). Written from the mathematical definition only; I looked at the authors'
code only after my first design failed (see 4.5) to see why theirs was fast; the only idea shared
is "one transfer matrix per radial step, Taylor model in the frequency", which the paper itself
states in sect. 4.1.

* Function: `Wt_l(w) = (1 - i w kappa_-/kappa_+) (yL yR' - yL' yR)(r = 29/20)`, where `yL`, `yR`
  are the exponent-0 Frobenius solutions of the polynomial ODE of item 1 at r = 1 and r = 2.
  `D_l = Delta P^2 (yL yR' - yL' yR)`, so in `Im w > -kappa_+/kappa_-` the zeros of `Wt_l` are exactly
  those of `D_l`. The prefactor only removes the pole of the normalisation `yL(1) = 1` at
  `omega = -i kappa_+`; `Wt_l` is holomorphic in `Im w > -2 kappa_+/kappa_- = -1.7366`.
* Radial series: Frobenius series at r = 1 and r = 2, then Taylor steps at 21 + 4 exact rational
  ordinary points up to the matching point 29/20. Tails by a geometric majorant induction:
  if `A(x) = sum A_j x^j` is the leading coefficient at the expansion point, `rho` is chosen with
  `sum_{j>=1} |A_j/A_0| rho^j <= 1/2`, and N is chosen so that
  `S_A + S_B/(N+1) + S_C/(N(N+1)) < 1` (resp. the analogous Frobenius inequality with the factor
  `n/(n - g')`, `g'` bounding the real part and frequency-variation of the indicial divisor);
  then `||c_k|| <= M rho^{-k}` for all k > N with `M = max` over the last 6 (5) computed
  coefficients, which bounds the value and derivative tails at `|x| < rho`. The induction is done in
  the Banach algebra of power series in the frequency with the l^1 norm, so the same bound covers
  the Taylor models.
* Frequency dependence: Taylor models `(p, e)` on discs `w = w_c + tau s`, `|s| <= 1`, degree < 24,
  remainder measured in the l^1 (Wiener) norm, exact rational centres, 256-bit Arb. One transfer
  matrix per radial step.
* Zero count: **argument principle on the boundary of the rectangle**
  `Q_l = [-1/8, R_l + 1/8] x [-61/100, 1/8]` (units kappa_-; `R_l/kappa_- = 126/5, 20, 152/5, 204/5,
  256/5, 306/5, 358/5, 82, 462/5, 514/5` as in the paper). The boundary is cut into diameters of
  discs; each diameter is cut into m >= 8 pieces; on each piece a mean-value-form enclosure of `Wt`
  (a convex ball) is shown to exclude 0, so the change of `arg Wt` over the piece equals the
  principal argument of the ratio of the end values, which is enclosed in Arb; the sum over the
  closed contour divided by 2 pi is enclosed and must contain exactly one integer.
  `Q_l` contains the paper's rectangle `[0,R_l] x [-3/5, 0]` in its interior.

### 4.2 Result for the paper's claim (l = 0..9, complete, nothing sampled)

| l | rectangle (units kappa_-) | winding number enclosure | zeros | segments | secs |
|---|---|---|---|---|---|
| 0 | [-1/8, 25.325] x [-0.61, 0.125] | [1.000000 +/- 1.4e-7] | **1** | 25 | 108 |
| 1 | [-1/8, 20.125] x [-0.61, 0.125] | [+/- 1.6e-7] | **0** | 21 | 97 |
| 2 | [-1/8, 30.525] x ... | [+/- 5.1e-7] | **0** | 25 | 198 |
| 3 | [-1/8, 40.925] x ... | [+/- 1.1e-7] | **0** | 33 | 215 |
| 4 | [-1/8, 51.325] x ... | [+/- 2.3e-7] | **0** | 42 | 227 |
| 5 | [-1/8, 61.325] x ... | [+/- 2.2e-7] | **0** | 49 | 274 |
| 6 | [-1/8, 71.725] x ... | [+/- 4.4e-7] | **0** | 60 | 367 |
| 7 | [-1/8, 82.125] x ... | [+/- 4.4e-7] | **0** | 71 | 489 |
| 8 | [-1/8, 92.525] x ... | [+/- 5.0e-7] | **0** | 82 | 585 |
| 9 | [-1/8, 102.925] x ... | [+/- 1.1e-6] | **0** | 93 | 527 |

(`code/argp_main.log`, per-segment records in `code/argp_out/l*.jsonl`.)

Consequences, all rigorous modulo Arb and my code:
* l = 1..9: `D_l` has no zero with `0 <= Re omega <= R_l`, `-0.61 kappa_- <= Im omega <= 0.125 kappa_-`.
* l = 0: exactly one zero, counted with multiplicity, in that rectangle. Since `D_0(0) = 0`
  exactly (constant mode), the zero at 0 is **simple** and there is no other. This re-proves the
  paper's Rouche statement (4.2) and its disc cover for l = 0 by one computation.
  Independently, my derivative jet gives `d/domega D_0 (0) = Delta(29/20) * 80.45 i = 5.000 i`,
  matching the paper's `D_0'(0) = i (r_+^2 + r_c^2) = 5 i`. **[N]**

This covers the full region the paper covers by its 415 discs + Rouche disc. Nothing was sampled.

### 4.3 Extra rigorous counts (beyond what the paper claims)

Same method, other rectangles (`code/argp_m1.log`, `code/argp_ext.log`, `code/argp_deep.log`):

| l | rectangle (units kappa_-) | zeros | meaning |
|---|---|---|---|
| 0 | [-1/8, 25.325] x [-0.85, 0.125] | **1** | no nonzero l = 0 QNM above -0.85 kappa_- |
| 1 | [-1/8, 20.125] x [-0.85, 0.125] | **0** | |
| 0 | [-1/8, 25.325] x [-1, 0.125] | **2** | 0 and exactly one more: the -0.8997 i mode (cf. item 2) |
| 1..9 | [-1/8, R_l + 1/8] x [-1, 0.125] | **0** each | no QNM with Im >= -kappa_-, Re <= R_l |
| 10 | [-1/8, 118.125] x [-1, 0.125] | **0** | l = 10 (L = 110, the weakest case of the uniform certificates), y <= 1.257: covers the mode-B, layer, mode-C, bent and the start of the C-I regions |
| 40 | [-1/8, 100.125] x [-0.61, 0.125] | **0** | L = 1640, y <= 0.276: mode B, layer, mode C regions |
| 100 | [-1/8, 12.125] x [-0.61, 0.125] | **0** | L = 10100, transition region wR = O(1): mode B / layer / lowest mode-C cells |

For `Im w <= -kappa_+/kappa_- = -0.868` a zero of `Wt` is a QNM in the usual (Leaver/Frobenius) sense;
the Hintz-Vasy identification is only needed, and only used by the paper, above that line.
Runs for l = 11, 12 (bottom -1) and l = 20 (Re w <= 203) were started and aborted for lack of
time before completing the contour; they produced no failure and no result.

These extra counts are independent rigorous evidence (for single values of l) that the paper's
uniform certificates for l >= 10 reach a true conclusion; they are of course not a proof for all l.

### 4.4 What was not covered rigorously by me

* `Re omega > R_l` for l <= 9 (paper: 3pi/8 ray) and everything for l >= 10 outside the rectangles
  of 4.3 (paper: uniform certificates). See item 5.

### 4.5 Remark on a failed first attempt

My first design carried the solution itself (not a transfer matrix) through the Taylor steps with a
frequency ball. This is rigorous but useless for |w| >~ 5: the enclosure radius is amplified by
about `exp(4.4 |w|)` (majorant growth of the oscillating second solution). Point evaluations with
that code are fine with enough precision (used for item 2). The transfer-matrix/Taylor-model design
removes the problem; this also explains why the paper's design is what it is.

## 5. Logic audit of the non-compact parts

### 5(a) High frequency, fixed l (sect. 3, 4.3)  **[READ] + [N] + [P]**

* Identity (3.1)-(3.2): re-derived. With `dx/ds = e^{i theta}`, `u(s) = psi(x(s))`:
  `u'' = e^{2 i theta}(V - omega^2) u + i theta' u'`, and for `Q = Re(conj(u) u') - g |u|^2`,
  `Q' = |u' - g u|^2 + [Re(e^{2 i theta}(V - omega^2)) - g^2 - g'] |u|^2 - theta' Im(conj(u)(u' - g u))`,
  and `|theta' Im(conj(u) w)| <= |w|^2 + theta'^2 |u|^2/4`. Hence `Q' >= B |u|^2` with B as in (3.2).
  Signs are right. For theta = 3pi/8, g = 0: `sqrt(2) B = wR^2 - 2 wR gamma - gamma^2 - Re V - Im V`;
  increasing in wR for wR >= gamma and concave in gamma, so checking `wR = R_l`, `gamma in {0, alpha_0}`
  against `sup (Re V + Im V)` over the path suffices. Correct.
* Endpoint decay (Lemma 3.1): `|u_L| = e^{Im(omega x)} |H_L|`, `Im(omega x) ~ q_- s` with
  `q_- = wR sin theta - gamma cos theta`; `q > 0` as soon as `wR > gamma cot theta` (0.414 gamma for 3pi/8).
  Near r_+ the flow `dr/ds = e^{i theta} F(r)` is `(r - r_+) ~ exp(2 kappa_+ e^{i theta} s)`: an inward
  logarithmic spiral for s -> -infinity because cos theta > 0; similarly at r_c. Correct.
* Continuation (Lemma 3.3, condition C-VI'): correct and necessary. The spiral winds infinitely
  often around the horizon, crossing the slit; what makes the argument work is that (1) up to the
  entry point the path is in the simply connected slit domain U, which contains no singular point,
  and (2) inside `D_h` minus its centre the *line* spanned by the outgoing solution is invariant
  under the local monodromy (exponent difference `i omega/kappa_h` is not an integer in the strip
  because `alpha_0 < kappa_+`), with `H` analytic on all of `D_h` because the radii (1/20 and 1) are
  the distances to the nearest other singular point. I see no gap. (The earlier winding-number
  criterion the authors withdrew would indeed have been insufficient.)
* Independent numerical test (`code/ray_test.py`, scipy, own integrator):
  - left half-ray: enters `D(1, 1/20)` and stays; its first crossing of the slit is at r = 0.98630
    (between r_- and r_+, distance 0.0137 from r_+), inside `D_+`; minimal distance to r_- is 0.0351.
  - right half-ray: lies entirely in `D(2,1)`; it swings out to r = 2.83 on the real axis;
    `max |r - 2| = 0.9869` (only 1.3 % inside the disc on whose boundary r_+ sits; fine, but this is
    the tightest geometric margin of the construction).
  - `sup(Re V + Im V)` over the ray and the resulting minimum of B at `wR = R_l` reproduce the
    paper's records to all printed digits: l = 0: B_min = 0.0361 (paper [0.0361 +/- 8e-5]);
    l = 9: 0.400 (paper [0.40]); l = 39: 5.47 (paper [5.5 +/- 0.05]). The critical frequencies
    (where B_min = 0) reproduce `R_l_P5.json` (18.33, 13.59, 22.69, ..., 85.60 for l = 9). 0 violations
    for l = 0..39.
* Monotone quantity argument (Prop. 3.4(1)): if `D_l(omega) = 0`, `u_L ∝ u_R` on the real axis,
  hence along the whole contour, Q -> 0 at both ends but Q' >= B|u|^2 > 0 a.e.: contradiction. Correct.

### 5(b) Uniform argument for all l >= 10 (sect. 5)  **[READ] + [P] + spot [N]/[R]**

* Reduction: with `L = l(l+1)`, `wR^2 = L E`, `g = sqrt(L) G`, `V = L V_0 + V_1`, the identity
  `B = L A + sqrt(L) B_1 + C` is exact (re-derived). With `h = L^{-1/2} <= h_0 = 110^{-1/2}`:
  (i) `A + h_0 min(B_1,0) + h_0^2 min(C,0) > 0` or (ii) `A >= 0` and `B_1 + h_0 min(C,0) > 0`
  each imply `B > 0` for every `L >= 110`. Correct (uses only `0 < h <= h_0`).
  Paths are flows `dr/ds = e^{i theta(s)} F(r)`, independent of L; E enters A linearly. So a finite set
  of interval inequalities on (path) x (E-box) x (gamma in [0, alpha_0]) is genuinely uniform in
  l >= 10 for every region described by `y = wR/(Omega sqrt(L))` alone: C-I (y >= 513/500),
  bent family (89/250 <= y <= 513/500), mode C (y down to 7/400 left, 3/50 right).
* Transition region `wR = O(1)`, `l -> infinity` (y -> 0): this is **not** covered by y-cells and the
  paper does not pretend it is. It is handled by two L-scaled constructions:
  - layer lemma: variable `r = r_+ + rho e^Z`, `rho = wR^2/(2 kappa_+ (L + 2 kappa_+))`; I checked the
    identity `V/wR^2 = e^Z (F_q/2kappa_+)(1/r^2 + eps F'/r)/(1 + 2 kappa_+ eps)`, `eps = 1/L`, and
    the validity ranges (`rho <= 2e-4 <=> y <= 0.01808`; right: `rho <= 2e-3 <=> y <= 0.0717`); the
    inequality is checked on boxes `rho in [0, rho_max]`, `eps in [0, 1/110]`, `1/wR in [0, 1/w_min]`,
    `gamma in [0, alpha_0]`, which is uniform in L and in wR >= 2 kappa_- (5 kappa_-).
    Outer real segment: `B >= L V_0(r_s) - sup|V_1| - wR^2`, with `L V_0(r_s) ~ e^{Z_s} wR^2 ~ 12 wR^2`:
    plausible with large margin; relies on monotonicity of V_0 (Lemma 2.1, verified).
  - mode B (wR <= 2 kappa_- left, <= 5.2 kappa_- right): real-axis start from the Frobenius solution
    in the scaled variable `r - r_+ = varsigma z`, `varsigma = 2 kappa_+/(L + 2 kappa_+)`,
    `L varsigma = 2 kappa_+ (1 - varsigma)` (checked), so the recursion is polynomial in
    `varsigma in [0, varsigma_max]`: uniform in L >= 110, includes omega = 0. Prop. 3.4(3)
    (sign of `Re m - g` at the start, then B > 0) is correct.
  - Dispatch: for y < 7/400 either wR >= 2 kappa_- (layer) or wR <= 2 kappa_- (mode B); for
    y >= 7/400 mode C regardless of wR (smallest wR there is 0.0175 Omega sqrt(110) = 1.64 kappa_-, so
    `q_- > 0`). Right side analogous (5 kappa_-/5.2 kappa_- overlap). The two halves are spliced at r_P
    by Prop. 3.4(2) with theta = 0 = g there. Complete; I found no uncovered (L, wR, gamma).
* Horizon layers: handled (tail discs with the tail-disc inequality for the y-cells; layer variable
  / Frobenius start for small y). The slit condition is machine-checked on all 86 complex paths
  (`homotopy_slit_L110.json`, replayed).
* Are the finitely many inequalities verified rigorously? They are evaluated in Arb on ball
  enclosures of validated complex ODE flows (Picard + Cauchy bounds). I replayed all of them
  (identical records) but did **not** re-implement bent family, mode C, layer, mode B. Path
  parameters come from floating point (scipy `quad`/`brentq`) but only select the path; that is
  legitimate.
* Independent numerical re-test of C-I: with my integrator `S_0 = 0.0141014`, `S_1 = 0.05513`
  (paper's rigorous enclosures over tube + tail discs: 0.0141223, 0.0552290), and the left side of
  the C-I inequality at y = 513/500 is `+3.2e-5` (with the paper's sups: `+1.0e-5`). Positive but
  thin: the bent/C-I hand-over at y = 1.026 has little room (pure-ray threshold y > 1.0008 + the
  `h_0` terms). **[N]**
* Independent rigorous cross-check of the *conclusion* for l >= 10: see 4.3.

### 5(c) Zero at omega = 0  **[R] (own), [P]**

Paper: Rouche on `D(0, 2/5 kappa_-)` with `|p_1| eps - |p_0| - sum_{k>=2}|p_k| eps^k - rem > 0`; correct
form of Rouche against `p_1 delta`. Replayed. My own count (4.2) gives exactly one zero of `D_0` in a
rectangle containing that disc, and `D_0(0) = 0` exactly, so the zero is simple; `D_0'(0) = 5i`
reproduced numerically. Lemma 2.3(6) (simple pole of the resolvent, rank one, constants) is the
standard consequence.

### 5(d) Application of Hintz-Vasy  **[READ against the arXiv source `cauchyhor-r.tex`]**

* Theorem used: Thm 1.1 (`ThmIntroMain`) = Prop. 2.17 (`PropRNdSPartialAsymp`) + Thm 2.24
  (`ThmRNdSPartialAsympConormal`) + Cor. 2.19. Text before Prop. 2.17: "there exists alpha > 0 such
  that 0 is the only resonance [of the forward problem in Omega_23] in Im sigma >= -alpha ... we may
  assume -alpha > -gamma_0". After Thm 1.1: "alpha can be any real number less than the spectral gap
  alpha_0 ... infimum of -Im sigma over all non-zero resonances", bounded by gamma_0.
  Conclusion: `u = u_0 chi + u'`, `u' in H_b^{1/2 + alpha beta_1 - 0, alpha}` near r = r_1, i.e.
  `e^{-alpha t_0} H^{1/2 + alpha/kappa_1 - 0}`.
* Conventions: `beta_1 = 2/|mu'(r_1)| = 1/kappa_-` (HV eqs. `EqRNdSRadialPointBeta`, `EqRNdSSurfGrav`), so the exponent is
  `1/2 + alpha/kappa_-` with the Cauchy-horizon surface gravity as in the paper; resonances are
  poles in sigma of the Mellin transform in `tau = e^{-t_*}`, decaying ones in `Im sigma < 0`; no time
  rescaling. `gamma_0 = mu(r_P) nu_min/4 = (1/2r_P) sqrt(mu(r_P)(2 - 3M/r_P))`: HV derive nu_min from
  `d^2/dr^2 (mu/r^2)` at r_P, which is Lambda-independent in form, so the formula holds here;
  value 2.5364 kappa_- > 0.6 kappa_-.
* "No resonances in `Im sigma >= -alpha` except a simple one at 0 with constant states, for every
  alpha < alpha_0 = 0.6 kappa_-" is exactly what Theorem A(a) + Lemma 2.2 + Lemma 2.3 give (the closed
  strip down to -0.6 kappa_- is proved mode-free, and the strip lies in `Im sigma > -kappa_+` where
  Wronskian zeros = resonances). The paper correctly notes that only Omega_23 resonances matter
  (HV Lemma 2.14(1)) and handles the "no global resonance on the contour line" caveat by moving
  alpha slightly.
* H^1: need `1/2 + alpha/kappa_- > 1`, i.e. `alpha > kappa_-/2`; available since `alpha < 0.6 kappa_-`
  gives regularity up to `H^{1.1 - 0}`. HV themselves state (remark `RmkRNdSHighReg`) that waves are in
  `H^1_loc` when the gap exceeds `kappa_1/2`. Lemma 2.3 (identification of HV resonances with
  Wronskian zeros; steps (3)-(5)) is standard radial-point reasoning and I found no flaw; it is
  the one place where the paper proves something HV only assert ("order of the pole at 0 ... known").
* Caveats (all acknowledged by the paper): smooth data only, linear scalar field, one parameter
  point; "failure of the Christodoulou formulation" is in the linear sense of Cardoso et al.

## 6. Verdict

**CORRECT, to the extent an audit of this size can establish; no gap or error found.**

| part | status |
|---|---|
| parameters, surface gravities, ODE, exponents, strip inside `Im > -kappa_+` | **[R]** exact, agrees |
| l <= 9, `Re omega <= R_l`, `-0.6 kappa_- <= Im omega <= 0`: no zero except simple 0 for l = 0 | **[R]** independent method + code (argument principle; nothing sampled); also **[P]** 415/415 discs |
| l = 10 (Re w <= 118, Im >= -1), l = 40 (Re w <= 100), l = 100 (Re w <= 12): no zero | **[R]** own code, see 4.3 |
| spectrum l = 0..12 (photon-sphere Newton converged for l = 1..10), dominant modes, asymptotics | **[N]** agrees with paper |
| Hermite identity, endpoint decay, continuation lemma, uniform reduction, coverage table | **[READ]** re-derived, sound |
| 3pi/8 ray inequality l <= 39, C-I inequality | **[N]** own integrator reproduces the paper's numbers; **[P]** replayed |
| bent family, mode C, layer lemma, mode B, slit check (l >= 10) | **[P]** replayed identically; mathematics **[READ]**; not re-implemented |
| Hintz-Vasy application | **[READ]** against source; matches |

Remaining risks, in order of importance:
1. The l >= 10 uniform certificates and the l <= 39 rays rest on the authors' Arb programs
   (two Arb implementations by the same AI workflow); an independent re-implementation of bent
   family / mode C / layer / mode B would close this. Thin margins exist (C-I hand-over ~1e-5 in
   units where Omega^2 = 0.014; mode-C worst margins ~1e-6..1e-3), but thin margins are not errors.
2. Everything rigorous, mine included, trusts Arb/python-flint 0.9.0.
3. No formal verification. My own code was written in a few hours and is itself unreviewed; its
   agreement with the paper on every count is evidence for both.

---------------------------------------------------------------------------------------------

## Appendix: files of this audit

| file | content |
|---|---|
| `code/setup.py`, `code/derive.py`, `code/polys.json` | exact parameters; symbolic derivation/verification of the polynomial ODE |
| `code/rig.py` | own Arb evaluator of the Wronskian (value + frequency derivative), tail bounds |
| `code/tm.py`, `code/argp.py` | own Taylor-model evaluator and argument-principle driver (item 4) |
| `code/argp_main.log`, `code/argp_m1.log`, `code/argp_ext.log`, `code/argp_deep.log`, `code/argp_out/` | results and per-segment records |
| `code/spectrum.py`, `code/spectrum2.py`, `code/l0ps.py`, `code/spectrum2_l01.log`, `code/spectrum2_b.log` | non-rigorous spectrum (item 2) |
| `code/ray_test.py` | numerical test of the 3pi/8 ray, slit condition and C-I inequality (item 5) |
| `code/cover_check.py` | exact check of the paper's disc cover |
| `code/replay_ld_all.py`, `replay_work/` | replay of the paper's certificates (item 3): `replay_stdout.log`, `replay_ld_all.log` |

Reproduce item 4: `cd code && python3 derive.py && for l in 0 1 2 3 4 5 6 7 8 9; do python3 argp.py $l; done`
(about 50 minutes on one core; python-flint 0.9.0).

Caveat on independence: both the paper and this audit use Arb through python-flint; the audit's
method (argument principle on rectangle boundaries, own majorants, own ODE normal form with the
extra factor `(r-r_-)(r-r_0)`, pole-removed normalisation) and code are otherwise independent.
`argp_out/l11_m1.jsonl`, `l20_ext.jsonl` and `l2_deep.jsonl` are incomplete (aborted) runs.
