# Four-copy qutrit Werner endpoint search

The target is strict negativity of the four-copy partially transposed Werner expectation at β=−1/2, on Schmidt rank at most two. We parameterize the coefficient matrix as C=AB*, where A and B are independent complex 81×2 factors. Every such coefficient matrix is included. No reality, Hermitian, stabilizer, marginal-rank or tensor-product restriction is imposed in the final optimization.

For t=−β the normalized objective is Σ_J(−t)^|J| ‖Tr_J C‖²_F / ‖C‖²_F. Floating-point descent applies four commuting maps X↦X−tI_i⊗Tr_i(X) and uses the analytic gradient in the real and imaginary coordinates of both factors. An independent exact evaluator reconstructs the actual binary floating-point factors as dyadic rationals, forms AB* over Gaussian integers and calculates each of the 16 partial traces directly. It checks the sign of the physical expectation at the represented final point. A difference check validates the analytic gradient. The exact evaluator returns zero at the explicit projector-product endpoint and −1/50 on that same matrix at t=51/100.

## Runs and results

The 304 starts comprised 48 each from six equality families and 16 random complex two-planes. In five families the core matrix is diag(1,1,0) on the first site, tensored with |u><v| on the other three sites. The tails use different dense vectors, identical dense vectors, independent logical vectors in the [[3,1,2]] code, two GHZ phases, or two orthogonal product vectors. The sixth family uses the four-site GHZ diagonal difference. We displaced both initial two-planes in their respective orthogonal directions at Frobenius amplitudes 0.035, 0.35, and 1, relative to the original factors. Every fourth batch first follows descent at t=0.53, 0.51 and 0.502 before optimizing at t=0.5. Seeds and factor construction are reproducible. There were 17,234 final-stage objective calls. Tomar had reported local minimization around a projector-product zero, and Mishra and Senthilkumar had analyzed the second variations of both projector-core and spin-flip zeros. The numerical experiment here concerns finite excursions, unrestricted independent complex updates, continuation and exact sign re-evaluation. [Tomar, Remark 10.1](https://doi.org/10.5281/zenodo.23992387) · [Mishra and Senthilkumar, §§6–7](https://github.com/anshM123/werner-npt-research/blob/cdbaf899902c0541e652c70451ea8f355e5208be/support-and-projector-notes/NOTES.md)

Two hundred of the final floating-point values were negative, with smallest −7.20×10⁻¹⁷. Their exact values were all positive. Across all 304, the least exact value was 3.2662794264×10⁻²³ at seed 20470659 and the greatest was 1.71149×10⁻¹². The file full.jsonl includes exact integer numerator and denominator for each endpoint, and reports convergence diagnostics.

A second search added a decreasing logarithmic barrier on all eight one-qutrit reduced states of vec(C), so the optimizer could explore full local supports before approaching a boundary. Twelve deterministic paths began at random planes, perturbed three-qutrit code tails, or a sum in factor coordinates of two distinct-location projector-core anchors. Six stages per path used μ=.025,.006,.0015,.0003,.00003,0 with a 10⁻⁸ regularizer. All 72 final rational points had strictly positive physical objective. At μ=.025 the least objective was 0.04457 and the least one-body eigenvalue among the twelve states was 0.08211. At μ=.00003 those values were 0.00005999 and 0.0001022. Releasing the barrier brought all twelve within 2.65×10⁻¹⁶ of zero. The marginal eigenvalues are floating-point diagnostics; the objective signs have exact integer checks. The search supplies neither a counterexample nor a proof of nonnegativity on arbitrary rank-two matrices.

## Reproduction

Tested with NumPy 2.3.5 and SciPy 1.17.0. From this directory run

```sh
OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 python search.py --seeds 16 --maxiter 165 --file rerun.jsonl
OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 python interior.py
```

The second command regenerates thick.jsonl. Solver trajectories may depend on the BLAS library and machine. The integer evaluation is performed anew on every returned point.
