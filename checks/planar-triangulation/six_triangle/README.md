# Exact checks for the six-site theorem

These checks use Python 3.11 or later, a C++20 compiler, and Lean 4.33.1. The C++ programs can be built on a personal machine with the standard library. The cone and height computations use exact integers and rational arithmetic.

```sh
cd checks/planar-triangulation/six_triangle
python3 -B one.py
c++ -std=c++17 -O2 -Wall -Wextra -Werror grid.cpp -o /tmp/planar-eight-slot
/tmp/planar-eight-slot
python3 -B joint.py
python3 -B profile.py
python3 -B four_collinear.py
c++ -std=c++20 -O2 -Wall -Wextra -Werror ap_local.cpp -o /tmp/planar-seven-local
/tmp/planar-seven-local
python3 -B ap_budget.py
cd ../six_site_audit
python3 -B triangle_grid.py
python3 -B progression.py
c++ -std=c++17 -O2 -Wall -Wextra -Werror one_chord_width7.cpp -o /tmp/planar-wide-chord
/tmp/planar-wide-chord
```

For the other six-site cases run these commands from the repository root.

```sh
python3 -B checks/planar-triangulation/six_site_rank.py
python3 -B checks/planar-triangulation/six_site_envelopes.py
python3 -B checks/planar-triangulation/six_site_geometry.py
python3 -B checks/planar-triangulation/six_site_heights.py
lean proofs/planar-triangulation/SixSiteBudget.lean
```

[Theorem and verification scope](../../../notes/planar-triangulation/six-site-summand.md)
