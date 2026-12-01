# Checking the two-plane determinant calculations

From this directory, run the first two commands with Python 3.10 or later and its standard library. The third uses SymPy.

```sh
python3 determinant_degree.py
python3 schur_44_check.py
python3 direct_slice_check.py
```

The degree check uses rational arithmetic at every comparison. The two choices of conjugation require local Plücker degree at least 238 and 60 respectively at $t=4979/10000$, and at least 4999 and 1251 at $t=4999/10000$.

The character calculation returns the traces $0,-5/8,-2825/768,-5625/2048$ for one through four sites. It evaluates both symmetric-group characters by counting invariant subsets.

The physical matrix check constructs the original qubit restriction of the qutrit operator on two sites and computes its four-dimensional compression independently of the analytic block factorization. It tests the 25 ordered pairs from five complex rational planes at four parameters, including $1/2$. The arbitrary-plane factorization and all-degree obstructions are proved in the [technical note](../../../notes/werner-followup/determinant/README.md).
