# The maximum number of runs-resistance extensions

Cole Dexter (@cole-dexter) and GPT-6 via Codex are co-authors and owners of this note and its accompanying calculations.

Frederik G. Faye's [OEIS A392406](https://oeis.org/A392406) asks how long it can take for an integer sequence to settle down when we repeatedly append its runs-resistance. We prove the exact formula
$$
\boxed{a(n)=3n-18\quad\text{for every } n\ge19.}
$$
The threshold is sharp, since $a(18)=37$. The first eighteen terms are
$$
6,5,5,7,9,13,15,17,19,21,23,25,27,29,31,33,35,37.
$$

The key estimate is that the binary part of a compressed continuation, measured from a change of symbol, has total weight at most **48**. This reduces the entire upper bound to checking compositions of weight at most 21, even for arbitrarily large seeds.

## Definitions and prior work

For a nonempty finite word $S$, let $\rho(S)$ be the list of lengths of its maximal constant runs. Let $H(S)$ count the iterations of $\rho$ needed to reach a singleton. A step preserving a length greater than one produces all ones, so $H$ is finite. Starting with $S$, append $H(S)$, then repeat on the longer word. Count the symbols appended through the **first symbol of the final constant run**, with count zero if that run already began in the seed. The maximum over all integer seeds of length $n$ is $a(n)$.

Faye gave the lower-bound family used below and a [generating script](https://oeis.org/A392406/a392406.py.txt). [@i-kacba's PR #110823](https://github.com/lefttosolve2/open-math-agents/pull/110823) formalized the stopping conjecture. [@jarik1999](https://github.com/lefttosolve2/open-math-agents/pull/110823#issuecomment-7320933087) published a Lean proof of termination on December 1, 2026. A [December 10 comment by @ckpxgfnksd-max](https://github.com/lefttosolve2/open-math-agents/pull/110823#issuecomment-7594501403) gives a second termination argument, the compressed recurrence, tests on binary windows, the special case of two long following runs and a computation through $n=72$. That comment leaves the general maximum open. We use those tests and the special case with credit. Our calculation retains the left boundary of the binary word, exhausts prefixes until none survive and uses their weight bound to prove the general formula. We repeat the finite checks needed for the theorem here.

## Passing to completed runs

Write words by concatenation and use $x^t$ for $t$ copies of the symbol $x$. For fixed nonempty $C$, $H(Ct)$ has one common value for all symbols $t$ distinct from the last symbol of $C$. Indeed, $\rho(Ct)=\rho(C)1$ in all those cases. When $t$ equals the last symbol, the final entry of $\rho(C)$ increases by one instead.

Suppose a raw run has just ended and the raw word so far has length at least two. Let $C$ be its word of completed run lengths. The next raw symbol will be $1+H(C)$. Once its new run reaches length $t$, the next symbol will be $1+H(Ct)$. Hence the next completed length is the **least positive** $t$ with $H(Ct)\ne H(C)$. Append this $t$ to $C$ and continue. If no such $t$ exists, the new raw run is infinite and contributes one symbol to the count.

For $p$ the last entry of $C$, it suffices to try $1$, then $p$ if $p>1$ or $2$ if $p=1$. Every compressed step changes $H$. Thus after the first switch away from $p$, the continuation is binary. Before that switch we can append at most two further copies of $p$. In fact, when the terminal run of $p$ in $C$ has size $j$, its height is constant in $j$ except possibly at equality with the preceding run size. Three consecutive changes are impossible. For a single run the height is one at every length greater than one.

## A uniform bound for a binary continuation

Let $w$ consist of consecutive compressed steps in $\{1,2\}$, starting with a symbol different from the preceding entry of $C$. The first run in $w$ therefore starts at a known boundary. Write $D=\rho(w)$ and delete its last entry to obtain $d$, the run sizes we know to be complete. Even when the greedy process stops, the tests below use no assumption that its final run is complete.

1. Every run in $w$ has length at most three, by the preceding observation. For adjacent run lengths $m,n$ in $D$, if $n=3$ then $m=2$, since both increases from one to two and from two to three changed the height. If $m=3$ then $n=1$. Two consecutive complete runs of size two are impossible when the latter run has symbol $1$. In that case the change in height from length one to two would be reversed by going to three, and the rule would give the third $1$ priority over switching to $2$.

2. At every switch after a completed run in $w$, let $D'$ denote the **full** word of compressed run sizes so far, including the part coming from $C$. Then
$$
H(D')\ne H(D'1),
$$
because the switch appends a $1$ to this encoding and changes the height one level below. Consequently $d$ has no three consecutive ones. Those would give three consecutive changes on increasing the terminal run of ones. Nor are three twos possible, by the symbol-$1$ rule above. A three is isolated. Thus every entry of $\rho(d)$ is at most two.

3. Form $E$ by discarding the first and last entries of $\rho(d)$. These remaining entries are complete run sizes in the full list of compressed run sizes, unaffected by either end. Every run of $E$ has length at most four.

   For a run of ones in $E$, the corresponding singleton runs of $d$ have distinct adjacent labels. The initial run of ones in $E$ may extend farther to the left in the full encoding. In that case use the actual sizes of that run, which still increase by one at each step. At a singleton with label other than $1$, appending $1$ to $D'$ starts a new run. Thus the preceding inequality gives $H(\rho(D'))\ne H(\rho(D')1)$. As the run of ones in $E$ grows, this can occur only at two adjacent sizes, one below and at the previous run size, or at size one if there is no previous run. All the remaining labels must be $1$. Since adjacent labels differ, there can be at most one such position on either side. This gives the bound four.

   For five consecutive twos in $E$, the corresponding doubled labels in $d$ must alternate between $1$ and $2$, because threes are isolated. At position four or five the label must be $2$. Stop $D'$ at the first copy of this doubled $2$. Then $\rho(D')=F1$ and $\rho(D'1)=F11$ where $F$ ends in $k\ge3$ twos. Their next encodings end in $k,1$ and $k,2$ with identical preceding parts. Encoding once more gives equal words because $k$ differs from both $1$ and $2$. This contradicts the required height change.

4. Use the following sufficient test $Q(x,y)$ for $H(Px)=H(Py)$ with any common nonempty initial word $P$. If $x=y$, accept. Otherwise require the same first letter, equal first run sizes, and at least two runs on each side. If any requirement fails, decline the test. If they hold, replace $x,y$ by $\rho(x),\rho(y)$ with their first entries removed and repeat. The discarded run is identical on both sides even if it merges with the end of $P$. Its encoding becomes part of the next common prefix, proving the test by induction.

   Write $w=xa$ with $a$ its last letter. Reject $w$ if $Q(x,w)$ holds, since the final step had to change height. If $a=2$ and $x=yb$ is nonempty, also reject when $Q(y,x1)$ holds. The preceding step changed height from $Py$ to $Px$, so an append of $1$ would change it back and take priority over $2$.

Beginning with the empty word, append each of $1,2$ in turn to each surviving prefix. Retain exactly those extensions passing the tests. The numbers of survivors for lengths 1 through 35, computed by the accompanying `A392406.py`, are

```text
2 4 8 10 15 23 28 39 50 61 75 89 91 94 100 107 106 108
102 101 97 85 79 69 60 52 40 28 20 12 9 5 2 1 0
```

Every actual prefix survives by induction. The maximum sum of entries of any survivor is 48. This proves the binary bound and also excludes infinite greedy continuations. A survivor need not be realizable.

## Three cases for the seed

Suppose $n\ge2$. The raw seed's last symbol either differs from its next extension or agrees with it. When it agrees and the last run already exceeds its predecessor, or is the only run, the constant tail has started. In every other case let $P$ denote the part of the seed's run-length word preceding the displayed terminal entries, and let $r$ be the sum of $P$. The symbol $q$ denotes the final seed run length.

**A. Different symbols.** The seed run lengths are $Pq$. The compressed recurrence starts immediately. At most two more copies of $q$ precede a binary tail of weight at most 48. Adding one for the final infinite run gives a bound $2q+49$. Since $n=r+q$, this is at most $3n-18$ unless $q+3r<67$.

**B. Equal symbols, equal last run sizes.** The seed run lengths are $Pqq$. The last run grows to $q+1$ and then either ends or continues forever. Applying case A at the new boundary gives a bound $1+2(q+1)+49=2q+52$. Since $n=r+2q$, a check is needed only when $4q+3r<70$.

**C. Equal symbols, preceding length larger.** The seed run lengths are $Ppq$ with $p>q$. The last run grows to $p$ before a change is possible. If it ends there, the compressed word is $Ppp$. Unless two further copies of $p$ are appended, the count is at most $p-q+p+49$. Since $n=r+p+q$, the remaining inequality is $p+3r+4q<67$.

### The exceptional case of two more copies of $p$

Consider case C with two further compressed steps $p,p$. The compressed word $Ppp$ ends in a run of $t\ge2$ copies of $p$. Two changes of height require a preceding run of size $t+1$. Thus the heights at the endpoints, with $t$ and $t+2$ copies, are equal. Appending $1$ at either endpoint gives first encodings $U,t,1$ and $U,t+2,1$, with $U$ ending in $t+1$. These two words have equal encodings, since both $t$ and $t+2$ differ from each neighbor. The append of $1$ preserved height at the first endpoint, so it preserves height at the second. A further $p$ also preserves it. The next raw run is infinite. The total is exactly $3p-q+1$.

In fact $r\ge5$. Suppose $r\le4$. If $t\ge3$, then $P$ includes a terminal $p$ and at least $t+1$ copies of a preceding label. This costs at least $2+4=6$. Hence $t=2$. Then $P$ ends in exactly three copies of a symbol, which must be $1$. No other entry fits before them since a preceding different symbol would cost at least two. Thus $P=(1,1,1)$. But $H(Pp^3)=2$ while $H(Pp^{3}1)=4$ for every $p\ge2$. The rule would therefore choose $1$ ahead of the second further $p$, a contradiction. It follows that $3p-q+1\le3(r+p+q)-18$, since $3r+4q\ge19$. The function `small` in the census supplies a redundant independent check on prefixes of weight at most four for $p\ge5$.

## Remaining finite calculation

Each exceptional inequality in A, B or C implies $r\le21$. The accompanying `A392406.cpp` enumerates every ordered composition $P$ of weight at most 21, including the empty word. It loops over the displayed positive final lengths satisfying the relevant strict inequality, and evaluates the compressed recurrence by direct run-length encoding. In B and C it first compares the heights before and after growing the last run. If unchanged, the run is already infinite and the count is zero. This includes the small cases needed for $2\le n\le18$, because their weights satisfy the strict inequalities automatically.

| Case | Inputs checked | Maximum of count minus $3n-18$ for $n\ge19$ |
| --- | ---: | ---: |
| A | 12,582,908 | $-17$ |
| B | 3,914,683 | $-23$ |
| C | 6,088,465 | $0$ |

All enumerated cases are feasible. For any specified positive run lengths, choose the final integer symbol equal to the next extension or different from it as required, and assign distinct other symbols to earlier runs. Hence the finite maxima for $2\le n\le18$ are exact. For a singleton the first append is zero. The seed $0$ gives $0,0,1,3,4,4,\ldots$, and a nonzero seed $x$ gives $x,0,2,2,4,5,4,4,\ldots$. This yields $a(1)=6$.

To reproduce both calculations from the repository root, run

```sh
cd computations/runs
python3 A392406.py
c++ -std=c++17 -O3 A392406.cpp -o census
./census
```

## Attainment

For $n\ge19$, take $p=n-6$ and Faye's family of seed run lengths $Pp1$, where $P=(2,1,1,1)$ and the final raw symbol is $6$. Direct encoding gives $H(Pp1)=5$, so the last raw run grows from one to $p$. The following table uses $p^j$ for $j$ repetitions.

| $j$ | $H(Pp^j)$ | $H(Pp^j1)$ |
| ---: | ---: | ---: |
| 2 | 3 | 3 |
| 3 | 4 | 4 |
| 4 | 3 | 3 |
| 5 | 3 | 3 |

The run ends at $p$, the next two completed runs each have length $p$, and the following run is infinite. The count is $(p-1)+2p+1=3n-18$, proving equality.
