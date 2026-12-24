# Checking the Meng paper

Run these commands here with Python 3.10 or later and GCC with 128-bit integer support. No Python packages are required.

```sh
python3 dimensions.py
python3 replay.py
python3 orbits.py
g++ -O3 -std=c++17 cross.cpp -o /tmp/meng72
/tmp/meng72
python3 finite6.py
```

The first two commands check the weights, dimension ranges and five seed examples. The replay compares the printed algorithm with a bitset search. The orbit check finds 21 complements meeting every diagonal pattern, verifies the four rejected orbits by explicit generators and exhausts the two surviving representatives. The C++ check scans all seven further deletions after zero and tests all 21 candidates separately. Both yield exactly three maximum sets.

The last command uses verify.py to exclude violations in dimension six for all 20 multiples of six through 120. It makes no inference about larger orders. For the earlier checks run `python3 verify_72.py` and `python3 verify_finite.py`. See the [technical note](../../notes/meng-cube-free.md) for the separate Lean results.
