# Reproducing the A397501 searches

Cole Dexter and GPT 6.2 Astra, November 2026. The [research note](../../notes/oeis-a397501-search.md) gives the conjecture, credits, interpretation, and official desk record. The programs print possible matching indices to standard output. Most print a progress summary to standard error. The table below records the completed runs.

| Program | Scope | Recorded result |
|---|---|---|
| `Pair.cpp` | All pairs of subsets of size at most two in the left half, `n=4k²−3`, `7≤k≤41` | Only Ionașcu’s four-term equality |
| `Local.cpp` | All signed words of span at most 13 on the left half, `7≤k≤50`. Center region only for span 13 with `7≤k≤95` and span 19 with `16≤k≤60`. | Only Ionașcu’s equality |
| `Prefix.cpp` | Terms may be single coefficients or alternating initial sums. Compare sums of two distinct terms for `7≤k≤37`, and sums of two distinct terms to one term for `38≤k≤92`. | No second compatible balance |
| `LocalPrefix.cpp` | An alternating initial segment followed by at most 14 arbitrarily signed coefficients, `7≤k≤64` | No second balance |
| `Period.cpp` | Heuristic search with signed periodic intervals of period at most 7, including endpoint edits, `7≤k≤47` | No candidate |
| `pell.py` | 2,498 odd rows from the three-consecutive-coefficient Pell family using odd Lucas indices below 15,000. Also 1,099 odd rows from the square-triangular Pell family in its first 2,200 iterations. | Neither sample intersects the square family. The sampled Pell families are disjoint. |
| `LocalGeneral.cpp` | Signed words of span at most 15 in the left halves of rows 103, 713, 1189, 33551, 40391, and 229969 | Three-consecutive-coefficient equalities at starting indices 38, 271, 12814, and 87839 in rows 103, 713, 33551, and 229969 respectively. No other hit. |
| `roots.py`, `Root.cpp` | 19,755 signed-pattern/root pairs for span at most 11, `51≤k≤20000`. Predict positions from simple roots away from the center, then check by clearing the consecutive binomial ratios. | 2,899,250 candidate positions before testing neighbors, 9,501,416 modular tests, zero hits. Sampling by position is heuristic. |
| `unchanged_signs.py` | All 2,924 odd rows from 155 to 6001 with three unedited sign patterns per row | 8,772 patterns, zero exact hits |
| `near_balance.cpp`, `check_matches.py` | Same rows and three starting patterns, with one to three sign flips | 13,513,274,772 row, pattern and index-pair iterations, 24 modular matches, zero exact hits |

In the first five rows of the table, `n=4k²−3`. The local scans take a signed word to have entries in `{−1,0,1}` and choose the orientation with first nonzero coefficient positive. With `m=⌊n/2⌋`, a span bound `L` and center mode enabled, the first nonzero index is at least `m−6k−2(L−1)`. In the original whole-half span-13 run, some terminal starts were tested by its companion center scan. The archived whole-half scanner includes those starts directly.

The fixed-row C++ scans use `2^61−1` and the polynomial-root scan uses `2^31−1`. The following commands use Bash, a C++20 compiler with unsigned 128-bit integer support, and Python 3.11 or later. Only the polynomial-root table generator requires NumPy. It used NumPy 2.3.5. Run the commands from this directory. They put generated tables and executables in a temporary directory.

```bash
source_dir="$PWD"
run_dir=$(mktemp -d)
cd "$run_dir"
for name in Pair Local Prefix LocalPrefix Period LocalGeneral Root near_balance
do
  g++ -O3 -std=c++20 "$source_dir/$name.cpp" -o "$name"
done

./Pair 7 41
./Local 7 50 6 6 0
./Local 7 95 6 6 1
./Local 16 60 9 9 1
./Prefix 7 37 4
./Prefix 38 92 3
./LocalPrefix 7 64 7 7 0
./Period 7 47 7 2
python3 "$source_dir/pell.py"
for row in 103 713 1189 33551 40391 229969
do
  ./LocalGeneral "$row" "$row" 7 7 0
done
OPENBLAS_NUM_THREADS=1 python3 "$source_dir/roots.py"
./Root 51 20000 0

python3 "$source_dir/unchanged_signs.py"
./near_balance 6001 > near_balance_observed.txt
diff -u "$source_dir/near_balance_expected.txt" near_balance_observed.txt
python3 "$source_dir/check_matches.py" near_balance_observed.txt
```

The last command ends with `exact matches 0`. To verify just the 24 archived candidates, run `python3 check_matches.py near_balance_expected.txt` from this directory.
