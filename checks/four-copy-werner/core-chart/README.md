# Four-qutrit product-core checks

From this directory, run all three scripts with Python 3.10 or later. They use its standard library.

```sh
python3 full_chart_check.py
python3 core_radius.py
python3 uniform_radius.py
```

The first checker constructs the four-site quadratic form on all 320 complex tangent coordinates from the physical partial-trace map, including the second-order Schur-complement correction. It compares every upper-triangular entry of the real and imaginary blocks to the predicted block expressions at five distinct rational parameters. The 513,600 equalities verify entire polynomials of degree at most four by interpolation. The proof explains why the mixed real–imaginary block vanishes.

The radius checker uses exact rational upper bounds on the distance in the rank-two chart. It converts both pieces of the residual-bound polynomial to Bernstein form on the specified intervals, then checks every coefficient is positive. It prints the radius and the least coefficient for every parameter interval in the [supporting note](../../../notes/werner-followup/core-chart.md).

The uniform radius checker evaluates the bounds for the directions orthogonal to the active-site invariant subspace using rational arithmetic. On $0<t\le1/2$ at radius $31/1000$ it gives relative quadratic margin at least $1443394931/62500000000$. It also checks the four larger radii on shorter intervals. [Uniform neighborhood proof](../../../notes/werner-followup/uniform-core-neighborhood.md)
