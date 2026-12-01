# Certifying a plane with unrestricted Bob support

Cole Dexter and GPT 6.2 Astra · Supporting note to the [four-copy Werner investigation](../four-copy-werner.md)

Let $A$ be a complex matrix with two independent columns of length 81. Every vector with Alice supported on this plane is $(A\otimes I)y$, where $y\in\mathbb C^{162}$ is arbitrary. Its Schmidt rank is at most two. Set $K(A)=16(A\otimes I)^*H^{\otimes4}(A\otimes I)$ with the unnormalized local Bell vector and $H=I-|\Omega\rangle\langle\Omega|/2$. The endpoint requires $K(A)\succeq0$ on every plane. A single negative value on a single plane establishes distillability.

The program accepts two columns of Gaussian integers. Rational denominators may be cleared column by column. For columns $a_i$ the $(i,j)$ block of $K(A)$ is the tensor product map $\Phi^{\otimes4}$ applied to $|\bar a_i\rangle\langle\bar a_j|$, with $\Phi(X)=2\operatorname{Tr}(X)I-X$. This follows by contracting each factor of $2I-|\Omega\rangle\langle\Omega|$ in its Alice indices. A direct check on an independent complex test vector reconstructs the quadratic form by all sixteen physical partial traces.

For each positive certificate the program writes $K(A)=(ZZ^*+R)/b^2$ with a Gaussian integer matrix $Z$ and positive integer $b$. Floating-point Cholesky proposes $Z$. All entries of the residual $R$ are computed with unbounded integers. If its Hermitian diagonal-dominance margin is $m>0$, the unscaled physical expectation on every normalized vector of the plane is at least $m/(16b^2\operatorname{Tr}(A^*A))$, because $\|(A\otimes I)y\|^2\le\operatorname{Tr}(A^*A)\|y\|^2$. A proposed counterexample is rounded to Gaussian integers and must have strictly negative exact quadratic form in both implementations. Either search may be inconclusive.

The five default planes gave the lower bounds below. The last four use one fixed dense perturbation of progressively smaller relative magnitude, starting from an exact product-plane zero.

| Plane | Certified physical lower bound (rounded down) |
|---|---:|
| Dense | 0.0669 |
| Perturbed, scale 2 | 0.0398 |
| Perturbed, scale 16 | 0.00121 |
| Perturbed, scale 128 | 0.0000192 |
| Perturbed, scale 1024 | 0.000000289 |

Run from the repository root with NumPy. The command prints the exact rational bounds for that run.

```sh
OPENBLAS_NUM_THREADS=1 python3 checks/four-copy-werner/plane_certificate.py
```

[Checker and input format](../../checks/four-copy-werner/plane_certificate.py) · [Certificate for a continuum of complex planes](projective-line.md) · [Reproducible two-sided searches](../../checks/four-copy-werner/unrestricted-search/README.md)

## A decision formulation for the unrestricted problem

Fix the Grassmannian chart $A=(I_2;Z)$, with $Z$ a complex $79\times2$ matrix. This chart is dense. Strict negativity persists under perturbing an Alice plane, so any negative witness can be chosen in this chart, even if its original plane was outside. An exact disproof is equivalent to the existence of its 316 real coordinates and a real $s>0$ with $\det(K(A)+sI_{162})=0$. The determinant is real by Hermiticity, can be written as a polynomial of degree at most 324, and vanishes for some positive $s$ exactly when $K(A)$ has a strictly negative eigenvalue. This formulation gives a finite decision problem. The exact calculations above cover particular families and leave this unrestricted feasibility question open.
