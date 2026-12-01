# Audit of hexagon:2610.00526v1 — logical structure

Paper: Chih-Yao Wu, "Rigidity of Newtonian Centered Co-Circular Central Configurations" (24 Oct 2026,
AI-written, 14 pp). Full text obtained: `dl/pdf_2610.00526` (PDF), `dl/src/main.tex` (source, SHA-256
e083b31caf7c6b6e..., the only source file; **no code or certificates accompany the paper** — the one
"computer" step is an exact rational evaluation, eq. (38)-(39), which we recomputed).
Text dumps: `2610.00526.txt`, `2611.00760.txt` (follow-up, 5550 lines, not audited line by line).

## Dependency graph

```
S2  normalisation: (3) Kp=c1, Omega p=0  ->  extremal atom (max p_i/d_i)  ->  rescaled lift X (period L>2),
    anchors 0 (mass 1) and 1 (mass b<=1), separation (6): |x-y| >= max(q_x,q_y); rows (7)
S3  Lemma 1 (weighted quadrature): phi>=0 decreasing convex ->0.
      V(t,s)=s*sum_{j>=0} phi(t+js) nondecreasing in s, R(t,s)=s*sum_{j>=1} nonincreasing in s   [triangle kernels + (10)]
      (8) min(s,h)phi(t)+V(t+h,h) <= V(t,s)
      (9) separated source with t_i>=d, q_i<=t_i  =>  sum q_i phi(t_i) <= d*sum_{j>=1} phi(jd)   [backward induction on (8)]
S4  k(t)=int_0^inf tanh(Ls/2)e^{-st}ds;  (14) sum_j k(|t+jL|) = (pi/L)csc(pi t/L)  [App. A];  (15) S=2log2/L
      => lifted rows (16); subtract rows at 0 and 1 -> (17); torque rows -> (18);
      A=C-U(.+1), B=U-C (Laplace densities w*pA, w*pB > 0)  =>  (19):
         L_A+R_B = U(1)+(1-b)D,   L_B+R_A = bU(1)-(1-b)D
S5  Chebyshev (21) => A/B >= c(t)=t(3t+1)/((t+1)(3t+2)) (22); with (19): 2b-1 > c(b)(2-b)  => b > 7/10 (26)
S6  f_L=A-B/4 (positive, decreasing, convex on t>=1: Lemma 2 + signs of f',f'',f''' (29)); g_L=B-A/4 (compl. monotone)
      Lemma 1 => (30)  => (31) F_L(b) >= 0;  (32) F_L(1)=0
S7  F(b) (L=infinity comparison) convex, F(1)=0; (37) F_L(b) <= F(b)+(1-b)/18 for L>=2;
      (38)-(39) exact rational: F(7/10) <= E < -(3/10)/18;  convexity => F(b) < -(1-b)/18 on [7/10,1)  => b=1 (41)
S8  b=1: L_A+R_B=U(1)=sum_j (A+B)(j); Lemma 1 bounds both tight; deficit decomposition (43) + strict
      monotonicity (11) => all gaps 1, all masses 1: lift = unit lattice
S9  L integer = n, all p_i equal, all gaps 2pi/n.  Converse trivial.
App. B (conserved cut interaction) is NOT used in the proof.
```

External results used: **none** (Cors-Hall-Roberts, Hampton, Wang, Tang-Zhu are cited for context only; the
equal-mass => regular step is not delegated to CHR, it comes out of the equality case in S8).

## Where the Newtonian exponent enters
Only through (14): the circular kernel 1/(2 sin(theta/2)) is the L-periodisation of a kernel k with *positive*
Laplace density tanh(Ls/2). All inequalities (Lemma 1, (22), shape of f_L, (37)-(39)) are statements about this
k. For the harmonic force (alpha=-2) the pair kernel is increasing, not decreasing/convex, so Lemma 1 has no
analogue: the proof does not "prove" the false harmonic statement.

## Points examined as possible failure modes (all resolved, see REPORT.md)
- ordering/convexity: only cyclic order on the circle is used; gaps < pi (hence L>2) is derived from centring.
- WLOG: choice of maximiser of p_i/d_i and of orientation — b<=1 and (6) follow from maximality; no loss.
- self-images in the lift: term S q_i kept in (16), cancels correctly in (17) (checked from raw forces).
- direction of inequalities in (23)-(25), (30)-(31), (37), (40).
- tangent extension in Lemma 1: f_L is NOT decreasing/convex on all of (0,inf) (fails below t~0.73), but the left
  source lives in t>=1 and the lattice samples are j>=1, so the extension is legitimate.
- division by U(1), B(t), (1-b): all nonzero where used.
- strictness in S8: T_i, M_i, B_0 deficits with strictly positive Laplace densities.
