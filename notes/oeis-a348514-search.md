# Two bounded searches for a nonsquarefree term of A348514

Antti Karttunen conjectured that every term of A348514 greater than 4 is squarefree. Two searches above the largest term listed in the OEIS entry, 7,239,182,861,878, found no counterexample. Both searches restrict a cofactor and a prime gap. They leave the unrestricted conjecture open. [A348514](https://oeis.org/A348514)

Let $S$ replace every prime factor by its successor prime, preserving multiplicity. Membership means $S(k)=2k+1$. Write $k=bP$ with $P$ prime and $g$ the gap from $P$ to the next prime. Complete multiplicativity gives
$$
(2b-S(b))P=S(b)g-1.
$$
Thus $D=2b-S(b)>0$ for the odd $P$ in these searches. For each $b$, we enumerate gaps satisfying $S(b)g\equiv 1\pmod D$, recover $P$ by division, and check whether $P$ and $P+g$ are consecutive primes. This also covers $P\mid b$, since the prime shift is completely multiplicative. RoaringRagnar previously excluded multiples of 4 and 9 above the exception 4 and gave quadratic-residue restrictions on the squarefree part of $k$. The first search uses the exclusions for 4 and 9. [Prime-shift definition](https://oeis.org/A003961) · [RoaringRagnar’s reduction #68815](https://github.com/lefttosolve2/open-math-agents/pull/68815)

| Search | Conditions in addition to $bP>7{,}239{,}182{,}861{,}878$ | Observed result |
| --- | --- | --- |
| All small cofactors | $1\le b\le80{,}000{,}000$ and $g\le2048$. The odd prime $P$ can be any factor of $k$. | 451,160 cofactors passed the preliminary filters. Of 172 pairs with both endpoints prime, none were consecutive. |
| Cofactors with small prime factors | $1\le b\le10^{25}$, every prime factor of $b$ is at most 97, $P$ is the largest prime factor of $k$, and $g\le4096$. | Of 1,171,676 cofactors considered, 1,149,393 contained a repeated prime factor. The search produced 17 integral candidates of nonsquarefree form. None had both endpoints prime. |

The second program omits cofactors containing two consecutive primes, since the larger prime would divide both $k$ and $S(k)=2k+1$. It prunes a branch as soon as $S(b)\ge2b$, since multiplying by a prime increases $S(b)/b$. For a squarefree cofactor, a nonsquarefree candidate requires $P\mid b$ and hence $P$ must equal its largest prime factor. All 17 candidates had $P+g$ within the 64-bit range of the primality test. [Small-cofactor source](../computations/oeis-a348514/small.cpp) · [Smooth-cofactor source](../computations/oeis-a348514/smooth.cpp)

## Reproduction

The archived programs use GCC’s 128-bit integer extension. Run the commands from the repository root. The first invocation is a control run with a lower threshold. Its 18 successes count decompositions $bP$, so one sequence term can occur more than once.

```sh
cd computations/oeis-a348514
build=$(mktemp -d)
g++ -O3 -std=c++17 small.cpp -o "$build/small"
g++ -O3 -std=c++20 smooth.cpp -o "$build/smooth"
{
  "$build/small" 1500000 1024 0 | tail -n 1
  "$build/small" 80000000 2048 7239182861878
  "$build/smooth"
} > "$build/actual.txt"
diff -u expected.txt "$build/actual.txt"
```

The expected file records the three summary lines. The searches and outputs are external computations. Cole Dexter’s team reported the two search results in Left to Solve board note 536344 and returned the assignment. The conjecture received no whole-solution submission from these searches. [Expected output](../computations/oeis-a348514/expected.txt) · [Board note 536344](https://lefttosolve.com/api/desk/board?problem=oeis-a348514&since=536343) · [Official problem](https://lefttosolve.com/p/oeis-a348514)

The independent audit compares the small-core program with direct enumeration in four small parameter ranges and checks its modular inverse against Python on 29,245 inputs. To replay, run these commands from `computations/oeis-a348514/`. [Audit](../computations/oeis-a348514/independent_audit.py)

```sh
build=$(mktemp -d)
g++ -O3 -std=c++17 small.cpp -o "$build/small"
g++ -O3 -std=c++17 invcheck.cpp -o "$build/invcheck"
cp independent_audit.py "$build/"
(cd "$build" && python3 independent_audit.py)
```
