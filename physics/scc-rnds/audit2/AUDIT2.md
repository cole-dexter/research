# Audit 2: independent re-implementation of the non-compact certificates

Zenodo 10.5281/zenodo.24285821 (RNdS, horizons 19/20, 1, 2; claim `Im omega < -(3/5) kappa_-`).
Continuation of `../audit/AUDIT.md`. Everything here is under `audit2/` (`code/`, `logs/`).
All code was written from the mathematics in the paper and its specification
`spec/uniform-certificates_zh.md`; the authors' programs were not used. Python-flint 0.9.0 (Arb),
at most 3 cores.

Legend: **[R]** proved rigorously by my own ball-arithmetic code; **[N]** numerical only;
**[DATA]** numbers taken from the authors' record files as data (they only select a path or a box,
every inequality on that path is re-verified here).

## 0. Result

**Every non-compact piece was re-proved with independent code. No inequality failed. No error was
found in the paper.** Together with audit 1 (compact part, l <= 9) this gives an independent
computer-assisted proof of Theorem A(a), modulo Arb, my own unreviewed code, and the analytic lemmas
(Hermite identity, Lemma 3.1, Lemma 3.3, Prop. 3.4), which were re-derived by hand but not formalised.

| piece | status | run time (1 core) | log |
|---|---|---|---|
| (a) 3pi/8 ray, l = 0..9 at the paper's `R_l` (and l = 10..39) | **[R]** all pass | 254 s | `cert_ray.log/.json` |
| C-I, y >= 513/500, all L >= 110 | **[R]** pass | 103 s | `cert_CI.log/.json` |
| bent family, 89/250 <= y <= 513/500, 67 cells | **[R]** all pass | 7 s | `cert_bent.log`, `cert_bent_0_66.jsonl` |
| mode C left, 49 cells, y down to 0.36*0.94^49 | **[R]** all pass | 117 s | `cert_modeC_L*` |
| mode C right, 29 cells, y down to 0.36*0.94^29 | **[R]** all pass | 53 s | `cert_modeC_R*` |
| layer lemma, left and right | **[R]** pass | 0.1 s | `cert_layer.log/.json` |
| mode B left (wR <= 2 kappa_-), right (wR <= 5.2 kappa_-) | **[R]** 126 + 312 boxes pass | 0.8 s + 2.1 s | `cert_modeB_*` |
| C-VI' slit condition + tail-disc lemma on all complex paths | **[R]** pass (inside each script) | | |
| (c) dispatch / coverage | **[R]** exact, pass | <1 s | `dispatch.log` |
| integrator self-test against the tortoise invariant | pass | 10 s | `selftest_tortoise.log` |

Reproduce: `code/run_all.sh` (about 9 min of CPU in total).

## 1. An error in my own first version (found and fixed) -- relevant as a warning

My first integrator returned "ALL OK" for every certificate while being **non-rigorous**:
python-flint silently truncates every `acb_series` to `ctx.cap` terms (default 10). My Taylor
coefficients beyond order 9 were therefore zero and the remainder bound vanished. I found this with
an independent invariant test (`selftest_tortoise.py`): along any path
`x(r(sigma)) - x(r_P) = sgn * int_0^sigma e^{i theta}` with `x(r) = sum_i log(r - r_i)/f'(r_i)`;
the "enclosure" missed the exact value by 8e-10. After the rewrite (section 2) the test encloses the
exact value with width 1e-18 on the rays and agrees to 1e-13 with quadrature on mode C paths.
All results reported below are from the corrected code.
I then looked at the authors' `rig_ray.py`/`rig_path2.py` for this one point only: they set
`ctx.cap = 80` with a comment about the pitfall, so their programs are not affected.

## 2. Method (own design)

`code/core.py`.

* Exact data: `f r^2 = -(Lambda/3)(r-r_-)(r-1)(r-2)(r-r_0)`, `Lambda/3 = 400/4301`, checked against
  `r^2 - 2Mr + Q^2 - (Lambda/3) r^4` and against `kappa_h = |f'(r_h)|/2` in exact rationals at import.
* Paths `dr/dsigma = sgn e^{i theta(sigma)} f(r)`, `sigma = |s|`, `r(0) = r_P`, theta piecewise polynomial.
  One validated step from a disc `D(m, rad)`:
  1. choose `b`, bound `M >= sup_{D(m,b)} |f|` (Taylor expansion of the Laurent polynomial
     `f = 1 - 2M/r + Q^2/r^2 - (Lambda/3) r^2` at `m` with explicit tail), `kap >= sup |Im theta|` on the
     complex disc of radius `h_c` around `sigma_k`, with `h_c M e^{kap} <= b - rad`. Then every solution
     starting in `D(m,rad)` exists for complex `|s - sigma_k| <= h_c` and stays in `D(m,b)`.
  2. Cauchy: Taylor tail after N = 32 terms at `h = h_c/6` is `<= b q^N/(1-q)` (about 1e-26).
  3. The Taylor polynomial is computed for the exact midpoint `m`; the dependence on the initial
     point is bounded through the scalar variational equation,
     `|dPhi_t/dr_0| = exp(int Re(sgn e^{i theta} f'(Phi)))`, with `f'` enclosed on small discs around
     the centre path (this avoids the wrapping effect; final radii are about 1e-25).
  This differs from the paper's integrator in the Picard box, the bound on `f`, and the propagation
  of initial errors (the paper uses the closed form `f(r(s))/f(r_init)` for constant angles).
* Inequalities are checked on the dense enclosure `r(sigma_k + T)`, `T` a sub-interval, with adaptive
  bisection in `T` (depth <= 30-40). Non-finite values fail (comparisons with NaN are false, and
  explicit finiteness tests are made before any `min`).
* Angles `3pi/8`, `pi/4` are Arb enclosures of the exact values. On pieces with `theta = pi/4` or
  `theta = 0` exactly, `cos 2theta`, `sin 2theta` are set to their exact values.
* Smoothstep pieces are defined with exact (dyadic) break points `sa`, `sb` and `z = (sigma-sa)/(sb-sa)`,
  so that theta is exactly continuous. (With the paper's `z = (sigma - s_d)/s_r` and a floating-point sum
  `s_d + s_r` as break point one has to make sure the same number is used on both sides; my paths
  differ from the paper's by one unit in the last place, which is immaterial.)

## 3. (a) High-frequency ray, l = 0..9 (and 10..39)  **[R]**

`code/cert_ray.py`. Path: `theta = 3pi/8`, `g = 0`, both half-rays from `r_P`, ended in the tail
discs `D(r_+, 1/100)`, `D(r_c, 1/50)` (left 133 steps to |s| = 207.62, right 235 steps to s = 79.03).

Re-derivation. `sqrt2 B = wR^2 - 2 wR gamma - gamma^2 - (Re V + Im V)`. For `wR >= gamma >= 0` this is
increasing in `wR` and **decreasing in gamma**, so the worst case is `(wR, gamma) = (R_l, alpha_0)`:
it suffices that `T_l := sup_path [L(Re V0 + Im V0) + Re V1 + Im V1] < R_l^2 - 2 R_l alpha_0 - alpha_0^2`.

Proved for each l (path tube by adaptive bisection, plus the whole tail discs):

| l | R_l/kappa_- (paper) | rigorous lower bound of min sqrt2*B/sqrt2 | paper's `min_B` | critical R/kappa_- (upper bound) | `R_l_P5.json` |
|---|---|---|---|---|---|
| 0 | 126/5 | 0.036109 | [0.0361 +/- 8e-5] | 18.33386 | 18.33366 |
| 1 | 20 | 0.025804 | [0.0258 +/- 3e-5] | 13.58621 | 13.58619 |
| 2 | 152/5 | 0.049693 | [0.0497 +/- 6e-5] | 22.69136 | 22.69128 |
| 3 | 204/5 | 0.080464 | [0.080 +/- 6e-4] | 31.71796 | 31.71792 |
| 4 | 256/5 | 0.118172 | [0.118 +/- 3e-4] | 40.71371 | 40.71366 |
| 5 | 306/5 | 0.156789 | [0.157 +/- 4e-4] | 49.69438 | 49.69390 |
| 6 | 358/5 | 0.207371 | [0.207 +/- 1e-3] | 58.66659 | 58.66651 |
| 7 | 82 | 0.264685 | [0.26 +/- 5e-3] | 67.64722 | 67.64682 |
| 8 | 462/5 | 0.328923 | [0.33 +/- 2e-3] | 76.62312 | 76.62279 |
| 9 | 514/5 | 0.400090 | [0.40 +/- 1.5e-3] | 85.59557 | 85.59541 |

(l = 10..39 with the `R_l` of `rl_highfreq.json`: all pass, see the log; e.g. l = 39: 5.4706.)
So the paper's `R_l` have a margin of 17-37 % over the critical values.

Side conditions, all **[R]**:
* tail-disc lemma: `Re(e^{i theta} f/(r - r_+)) >= 0.00139 > 0` on `D(r_+, 1/100)`;
  `Re(e^{i theta} f/(r - r_c)) <= -0.0430 < 0` on `D(r_c, 1/50)`; `B > 0` on both whole discs.
* C-VI': left half: the tube lies in `U` up to piece 901 of 1064 and in `D(r_+, 1/20)` from piece 598
  on (max distance 0.04988 in that part); right half: the whole tube lies in `D(r_c, 1)`,
  max `|r - r_c| <= 0.98974` (the tightest geometric margin of the paper, 1 %; it holds).
* `q_+- = wR sin theta - gamma cos theta > 0` for `wR >= R_l`.

Conclusion: for l = 0..9, `D_l` has no zero with `Re omega >= R_l`, `0 <= -Im omega <= (3/5) kappa_-`
(given Prop. 3.4(1), Lemma 3.1, Lemma 3.3).

## 4. (b) Uniform certificates, all l >= 10

Re-derivation of the split. With `V = L V0 + V1`, `wR^2 = L E`, `g = sqrt(L) G`:
`B = L A + sqrt(L) B1 + C` with `A = cos2th (Re V0 - E) - sin2th Im V0 - G^2`,
`B1 = -2 sqrt(E) gamma sin2th - G'`, `C = cos2th (Re V1 + gamma^2) - sin2th Im V1 - th'^2/4`
(exact). For `0 < h = L^{-1/2} <= h0`: (i) `A + h0 min(B1,0) + h0^2 min(C,0) > 0` or
(ii) `A >= 0`, `B1 + h0 min(C,0) > 0` imply `B > 0`. Checked as stated, with `E` an interval (cell)
and `gamma = [0, alpha_0]` an interval.

### 4.1 C-I (y >= 513/500)  **[R]**   `code/cert_CI.py`
Pointwise version (weaker than the paper's, and sufficient): at every point of the ray and on the
tail discs `E_I - 2 sqrt(E_I) a0 h0 - a0^2 h0^2 - (Re V0+Im V0) - h0^2 max(Re V1+Im V1, 0) > 0`,
`E_I = (513/500)^2 Omega^2`; plus monotonicity in y. Also the paper's form with separate suprema:
see the numbers in section 6.

### 4.2 Bent family  **[R]**   `code/cert_bent.py`
Cells `y in [89/250 + j/100, 89/250 + (j+1)/100]`, j = 0..66 (exact rational end points; E-interval =
hull of the two end-point balls). Parameter sets as in the paper: `(0,0.4,25,15,0.85,14.9)` for
j <= 4, `(0,0.3,25,15,...)` for j = 5..7, `(0,0.3,15,15,...)` for j >= 8. All 67 pass.
* Core `|s| <= 1` (paper: 0.6), my own argument instead of the Taylor/Cauchy one:
  `d/ds V0(r(s)) = V0'(r) e^{i pi/4} f(r)`, `V0'(r) = -2 (r - r_P)(r - r_P2)/r^5`, and
  `r(s) - r_P = s e^{i pi/4} phi(s)` with `phi(s)` in the convex hull of `f` over the tube; hence
  `-Im V0(r(s)) >= s^2 min Re[phi (r - r_P2) f(r)/r^5]` and
  `A >= s^2 (m - K^2 (1 - (s/s1)^2)^4) =: s^2 Atilde`, `Atilde >= 9.97e-6 > 0` (value at s = 0:
  `Omega^2 lambda^2 (1 - k_K^2) = 1.77e-5`). Then criterion (ii) is checked there.
* Elsewhere: (i) or (ii) on every sub-interval; whole tail discs; tail lemma
  (`>= 0.00126` left for d_out = 0.4, `<= -0.042` right); C-VI' (right half-paths entirely in
  `D(r_c,1)`, max distance 0.566; left: in U, then in `D(r_+,1/20)`).
* Controls: with the first parameter set the check fails for y <= 0.36 as it should;
  `float_check_bent.py` (scipy, independent formulas) finds 0 violations in range and violations
  outside. **[N]**

### 4.3 Mode C half-paths  **[R]**   `code/cert_modeC.py`
Cells `[9/25 (47/50)^{k+1}, 9/25 (47/50)^k]`, k = 0..48 (left), 0..28 (right), exact end points.
Path parameters `(s_d, s_r, theta_inf, rho_t)` per cell **[DATA]** from `cert_modeC_cells_L110.jsonl`.
Criterion (i) with g = 0 on the whole path and on the whole tail disc, tail lemma, entry into the
tail disc after theta is constant, C-VI', `0 < theta_inf < pi/2`, `q > 0` at the smallest `wR`
(L = 110: 1.6299 kappa_- left, 5.6184 kappa_- right). All 78 cells pass without subdividing E.
The cells on which the authors' driver reported FAIL (y < 0.01736 left, y < 0.0598 right) are not
used by the paper and were not tried.
Controls: a path of one cell fails for E far outside its cell (y = 0.6, 0.9, 0.05, 0.01) and a scipy
evaluation of the criterion gives min 7.05e-4 for cell 3 (paper record: [6.76e-4, 7.89e-4]). **[N]**

### 4.4 Layer lemma  **[R]**   `code/cert_layer.py`
Explicit paths, no ODE integration. I use `theta_inf = 4pi/9` exactly. Identity
`V/wR^2 = e^Z (Fq/2kappa_+)(1/r^2 + eps f'/r)/(1 + 2 kappa_+ eps)` and the right-hand analogue
re-derived. Verified `cos2th (Re v - 1 + a^2) - sin2th (Im v + 2a) - b^2 th_s^2/4 > 0` on
`tau x rho x eps x b x gamma` boxes (rho in 4 resp. 8 pieces, b in 2 resp. 4), arc, straight segment
down to `Re Z = -6` and the whole disc `|e^Z| <= e^{-6}`; outer real segment
(`L V0(r_s)/wR^2 - 1 - sup|V1| b^2 >= 9.45` left, `>= 30.9` right); path inside
`D(r_+, 2.437e-3)` resp. `D(r_c, 0.06624)`; `q >= 1.86 kappa_-` resp. `4.82 kappa_-`.
Floating-point minimum of the left inequality: 0.358 (paper's enclosure lower bound: 0.346).

### 4.5 Mode B  **[R]**   `code/cert_modeB.py`
ODE for `y = R/P`: `Pd Delta y'' + Pd (Delta' - 2 i omega H) y' + (-L Pd - i omega Pd H' + omega^2 q) y = 0`
derived independently (exact polynomial arithmetic; divisibility of `r^4 - H^2` by `(r-r_+)(r-r_c)`
and `H(r_+) = 1`, `H(r_c) = -4` asserted). Scaled Frobenius recursion with `sigma` as an interval
`[0, sigma_max]`, `omega` a box; tail by a geometric majorant (40 terms, ratio 1/50..1/5).
`m = f/r - i omega H/r^2 + Fq z y_z/y`. Then the ramp inequality on `[z_a, z_b]` (400 geometric
pieces, `x - x_a` accumulated piecewise), ramp ends inside, outer segment.
Boxes: my own grid of step `kappa_-/10` in both variables with dyadic refinement on failure;
`eta` in {0.2, 0.05} kappa_-, `X_g` = 100 (left), 20 (right), `z_b` = 30 (left), 9.44 (right),
`z_a = max(0.3, 1.5 (wR_max/2 kappa_h)^2)` rounded up to 1/1000.
Left: 126 boxes (118 grid boxes + the two boxes `[0.1,0.3] x [0.5,0.6]` split in 4 each), right: 312.
Agreement with the paper's records on the first box: `Re m_L + gamma + eta` in [0.006846, 0.011141]
(paper [0.00683455, 0.0111161] with `z_a` = 0.3), layer worst 1.3976e-4 (1.3955e-4), outer 0.0142032
(0.0142031); right: [0.03698, 0.04141] (paper [0.0368759, 0.041291]). The same two parent boxes fail
at the coarse level as in the paper.

## 5. (c) Dispatch  **[R]**   `code/dispatch.py`, `logs/dispatch.log`
* l <= 9: audit-1 rectangle `[-1/8, R_l + 1/8]` and the ray region `[R_l, inf)` use the same rational `R_l`.
* l >= 10 (L >= 110), all in exact rationals except three comparisons with `Omega^2` (Arb):
  bent cells tile `[89/250, 513/500]`; C-I starts at 513/500; mode C tiles `[y_L, 9/25]`,
  `[y_R, 9/25]` with `9/25 > 89/250`, `y_L = 0.0173607 < 7/400`, `y_R = 0.0598426 < 3/50`;
  below `y_L`: `rho <= y_L^2 Omega^2/(2 kappa_+) = 1.8434e-4 < 2e-4`, so the layer lemma applies for
  `wR >= 2 kappa_-`, and mode B covers `wR <= 2 kappa_-` (boxes tile `[0,2] x [0,0.6]`, area check exact);
  below `y_R`: `rho <= 1.3920e-3 < 2e-3`, layer for `wR >= 5 kappa_-`, mode B up to `5.2 kappa_-`
  (boxes tile `[0,5.2] x [0,0.6]`).
  No gap in `(l, wR, gamma)`.

## 6. Remarks on the paper (nothing invalidating)

Wrong: nothing found.

Imprecise:
1. Sect. 4.3: "increasing in wR and concave in gamma, so it suffices to check gamma in {0, alpha_0}".
   The expression is simply decreasing in gamma; only `gamma = alpha_0` matters. Harmless.
2. Sect. 5.2: `S0 = sup(Re V0 + Im V0)`. The recorded value 0.0141222900615 is an upper enclosure over
   tubes and tail discs, not the supremum; the true supremum over the ray is
   `S0 in [0.0141014049, 0.0141014053]` (rigorous) (and `S1 in [0.05512486, 0.05512487]`, paper 0.0552290).
   With the true suprema the C-I inequality at y = 513/500 holds with margin 3.2e-5
   (paper/independent checker: about 1e-5), i.e. the "thin" hand-over is less thin than it looks.
3. Sect. 5.5: "sup|V1| <= 0.00118874". An interval evaluation with 4000 sub-intervals gives the upper
   bound 0.0011887457 (so the printed number is a truncation of an enclosure, not an upper bound of
   it); the actual maximum is about 0.00118449 (numerical), so the statement is true.
4. Records' "worst" fields are lower ends of enclosures on the authors' fixed subdivision, not minima
   of the inequalities; e.g. the mode C values 3e-8 do not mean that the inequality is nearly
   violated: with adaptive subdivision all cells pass immediately (true minima are of the order of E).

Unnecessary:
5. Two of the three bent parameter sets: `(0, 0.4, 25, 15, 0.85, 14.9)` alone passes all 67 cells
   (and in fact up to y = 1.106), by my check.
6. The separate dispatch thresholds 7/400 and 3/50: one can dispatch directly at the exact cell
   bottoms `y_L`, `y_R` (section 5).

## 7. What still rests on what

* Arb / python-flint 0.9.0 (common to the paper, audit 1 and audit 2).
* My own code (about 1000 lines, written in one session, unreviewed). Evidence for it: the tortoise
  invariant test, negative controls, floating-point cross-checks, and agreement of every comparable
  number with the paper (section 3 table, mode B first box, S1, critical R).
* The analytic statements (Hermite identity, endpoint decay, continuation lemma, Prop. 3.4): by hand.
* Mode C path parameters are read from the authors' records; this cannot affect rigour.
* Not redone here: compact part for l <= 9 (audit 1), Hintz-Vasy application (audit 1, by reading).
* Nothing in items (1), (2) of the task now rests on the authors' programs alone.

## 8. Files

| file | content |
|---|---|
| `code/core.py` | constants, potentials, validated complex-flow integrator, adaptive checks, C-VI' check |
| `code/cert_ray.py`, `code/cert_CI.py` | (a) and C-I |
| `code/cert_bent.py`, `code/cert_modeC.py`, `code/cert_layer.py`, `code/cert_modeB.py` | (b) |
| `code/dispatch.py` | (c) |
| `code/selftest_tortoise.py`, `code/float_check_bent.py` | self-test of the integrator, numerical cross-check |
| `code/run_all.sh` | runs everything |
| `logs/` | outputs of the final runs |
