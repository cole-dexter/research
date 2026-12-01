# Independent replication of the finite verification

Written from `notes/verification-spec.md` only (no other file of the project was read).
Single source file `src/main.rs`, Rust, no external crates.

    cargo build --release
    ./target/release/replication verify                  # the proof (3 threads, ~5 s)
    ./target/release/replication negative --minw 0.02    # negative control (chat sign flipped)
    ./target/release/replication sample                  # float sanity ranges
    ./target/release/replication selftest                # consistency tests of the machinery

Output of all four is in `results.txt`.

## What is proved

For each chart the root parameter box (a superset of the chart domain; endpoints rounded outward:
A: g1 in [2.0943951023931, 2.95+ulp], g2 in [1.66, 2.95+ulp], beta in [0, 2pi+];
B: g1 in [2.94-ulp, pi+], a in [0,1], beta in [0, 2pi+]) is cut into an 8x8x32 grid and then
bisected adaptively (widest side). A box is terminal if

* **outside** (chart A only): `g2.lo > g1.hi`, or `g1.hi + 2 g2.hi < 2 pi` (i.e. g2 < g3), or the
  enclosure of some `lambda_i` is `< 0` on the whole box; or
* **certified**: enclosures over the whole box give `N > 0`, `gradG2 > 0`, and for one of
  `k = k_a`, `k = k_b`: `|k(0)|^2 > 0`, `chat < 0`, and (`q > 0` or `q < 0` or `P > 0`).

Otherwise it is bisected; below the minimum width (1e-7) it would be reported FAILED.
If there are no FAILED boxes, the Claim holds at every point of `K_A` / `K_B`.
(The Claim is certified on whole boxes, including the parts of boundary boxes that stick out of
the domain; this is stronger than needed.)

## Method

* `Iv`: interval arithmetic; each `+ - * / sqrt` is done in round-to-nearest and the result
  widened by one ulp outward (bit-level next-up/next-down).
* `TM`: first-order Taylor model in the three parameters, `c0 + c1 t1 + c2 t2 + c3 t3 + [-e, e]`,
  `t in [-1,1]^3`, where `p_i = centre_i + radius_i t_i` exactly covers the box.
  - `+,-`, scaling: coefficientwise in floats; `e` gets the input errors plus `2^-48 * sum|c_i|`
    (>= the rounding errors, which are <= 2^-53 relative per operation).
  - product: linear part of the product; the quadratic part `sum a_i b_j t_i t_j` is bounded
    using `t_i^2 in [0,1]` (centred) and `|t_i t_j| <= 1`; cross terms with the errors are added;
    rounding bounded by `2^-48 * (|a0|+ra)(|b0|+rb)`.
  - `1/x`, `sqrt`, `sin`, `cos`, `x^4`, `x^5`: `f(a0) + f'(a0)(x-a0) + R`, with `f(a0)`, `f'(a0)`
    enclosed in `Iv`, and the Lagrange remainder `R = f''(xi)/2 (x-a0)^2` enclosed using an
    interval bound of `f''/2` over the range of the argument (one-sided where `f''` has a sign).
    `1/x` and `sqrt` return an invalid model unless the argument range is certified > 0
    (or < 0 for `1/x`).
  - every error expression is a sum of non-negative floats, evaluated in round-to-nearest, then
    multiplied by `1 + 2^-30` and increased by `1e-300` (covers its own rounding and underflow).
* `Jet`: values and first and second derivatives in `v = (x, y)` at `v = 0` (product, reciprocal
  and square-root rules), with `TM` coefficients. All quantities of the spec are computed
  literally as written there (no identities such as `rho_i(0) = 1` or `G(0) = 0` are used; the
  constant `1/9` in `G` does not enter because only derivatives of `G` are needed).
* sin/cos of a double: own argument reduction `r = x - k*pi/2` (with `k*fl(pi/2)` split exactly
  by one fused multiply-add, and `pi/2 - fl(pi/2)` in `[6.1232339957367e-17, 6.1232339957368e-17]`),
  then degree-25/24 Taylor polynomials in interval arithmetic with remainder bounds
  `1/27! < 1e-27`, `1/26! < 1e-26` (valid since `|r| <= 1` is checked). libm sin/cos are used
  only in the float sanity code and in one branch-ordering heuristic.
* NaN/inf: an invalid model has NaN coefficients and infinite error; these propagate through all
  arithmetic, every range computation maps non-finite data to `(-inf, +inf)`, and every
  certification test has the form `finite lower bound > 0` / `finite upper bound < 0`.

## What the rigor rests on

1. IEEE-754 binary64 round-to-nearest with correctly rounded `+ - * / sqrt` and a true `fma`
   (Rust `f64::mul_add`), no fast-math (Rust never reorders float operations).
2. The two decimal constants enclosing `pi/2 - fl(pi/2)`, and `fl(pi) < pi < nextup(fl(pi))`.
3. Correctness of the code as a transcription of the spec and of the rounding analysis sketched
   above (pencil-and-paper analysis; not machine-checked). Supporting, non-rigorous evidence:
   `selftest` compares the jets with finite differences of a separate direct evaluation, and
   checks ~1e6 Taylor-model enclosures against float values at random points of random boxes.
4. The compiler and CPU working as documented.

## Sanity checks

* `sample`: float evaluation at 200,000 random domain points per chart (some on faces).
* `negative`: same run with the test `chat < 0` replaced by `chat > 0`; it certifies 0 boxes.
