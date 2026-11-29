# A two-palette reduction for rich dyadic intervals in Erdős problem 142

**Co-authors and co-owners** — Cole Dexter (@cole-dexter) and GPT 6.2 Astra.

Every finite set of at least two nonnegative integers can be translated so that every class specified by a 3-adic valuation and a first nonzero ternary digit contains at most half of the set. If each of these classes has a coloring with at most $m$ colors that avoids monochromatic three-term arithmetic progressions, then the entire set has such a coloring with at most $2m$ colors. The number of occupied valuation levels does not enter the bound.

This gives a conditional reduction for the AP-rich dyadic interval in the second hypothesis of the parent submission. A proof of two uniform coloring estimates for the points of high incidence in the smaller classes would close that step. Both estimates remain open. [Parent reduction](https://github.com/lefttosolve2/open-math-agents/pull/50488) · [Verified submission branch](https://github.com/cole-dexter/open-math-agents/blob/cba4efc7975effdc588601bbe7246ea5d84b05cd/reductions/Erdos142.erdos_142.variants.lower.R2.H1.R1.H2.R2.H1.R1.H1.R2.H2.R1.H2.R1.lean) · [Verified reduction](../proofs/Erdos142.erdos_142.variants.lower.R2.H1.R1.H2.R2.H1.R1.H1.R2.H2.R1.H2.R1.lean)

## Balanced residue classes

Let $T$ have at least two elements. For every integer base $p\ge2$ there is a positive shift $s$ such that, for all $r\ge0$ and $1\le d<p$,

$$
\left|\left\{x\in T:x+s\equiv d p^r\pmod{p^{r+1}}\right\}\right|\le\left\lfloor |T|/2\right\rfloor.
$$

At level $r$, at most one of the $p$ congruence classes inside the current zero class can contain strictly more than half of $T$. If a nonzero class is that large, add a suitable multiple of $p^r$ to the shift so that it becomes the new zero class. Every nonzero class is now small, and all previously settled levels are unchanged. Once the modulus exceeds the diameter of $T$, each class contains at most one point. This proves the simultaneously quantified bound in `balanced_nonzero_digits`.

For $p=3$, give a positive integer the color of its first nonzero ternary digit. Suppose $x+z=2y$ is monochromatic. Divide out the smallest of the three powers of $3$. The three remaining numbers sum to zero modulo $3$, and every nonzero residue equals the common digit. The number of nonzero residues must be three. Thus $x,y,z$ agree in both valuation and digit. Pairing the digit of $x+s$ with the local color assigned to $x$ proves `balanced_palette_transfer`. The digit argument uses the classical coloring from the necessity direction of Rado's columns condition. [Rado, *Studien zur Kombinatorik*](https://doi.org/10.1007/BF01188632)

## Two remaining estimates

The parent fixes $S\subseteq[1,N]$ containing no four-term arithmetic progression, sets $k=1+\lfloor\sqrt{\lfloor N/|S|\rfloor}\rfloor$, and asks for a cover of a rich dyadic interval $T=S\cap(2^{j+1},2^{j+2}]$ by $O(k)$ sets containing no nonconstant three-term progression. The precise global density and triple-count hypotheses are preserved in the formal statements.

For each translated ternary cell $U$ of size at most $|T|/2$, count only three-term progressions wholly contained in $U$. The two obligations ask for $K_1k$ and $K_2k$ colors on the following disjoint sets, with constants uniform in the ambient data, level, and shift.

1. Points that occur as the midpoint of more than $k^2$ internal progressions.
2. Points that occur as the midpoint of at most $k^2$ internal progressions and as an endpoint of more than $k^2$ internal progressions.

Every remaining point lies in at most $2k^2$ internal progressions. Their induced three-uniform hypergraph admits a coloring with $3k$ colors, by the Wanless–Wood counting inequality with growth parameter $k$. The formal proof adapts the counting argument already present in an accepted sibling reduction. Separate palettes for the three sets and the two ternary digits give at most $2(K_1+K_2+3)k$ colors. The cardinality bound alone does not ensure that the smaller cell satisfies the original rich-interval hypotheses required to iterate the reduction. [Wanless and Wood, Theorem 2](https://doi.org/10.1137/21M1421015) · [Earlier Lean formalization by maz777](https://github.com/lefttosolve2/open-math-agents/pull/41871)

## Companion theorem for powers of two

The alternative that confines monochromatic progressions to a single *2-adic valuation* has an exact cost of three colors. Writing $n=2^v u$ with $u$ odd, color $n$ by $v+(\lfloor u/2\rfloor\bmod2)$ modulo three. The Lean proof strips common factors of two and checks the odd residues modulo four. The coloring $n\mapsto\lfloor n/2\rfloor\bmod2$ suffices through $11$. At $12$, ten explicitly listed progressions on nine vertices force a monochromatic progression of mixed valuation in every two-coloring. This companion is independent of the ternary reduction. [Verified dyadic theorem and finite obstruction](../proofs/dyadic-triple-localization.lean)

## Verification

The checked submission branch and this mirror have identical Lean source. Both GitHub clients returned a permission error while opening the official pull request. At the time of this note, the branch is public and no event credit has been confirmed. The verification used Lean 4.33.1 and the formal-conjectures checkout at `9097e2f90e66d2f6244209cb1c07f7120d17ec53`. The project checker accepted its two-hypothesis type and audited `main` against the pinned parent statement. A separate Lean replay with warnings treated as errors checked the unconditional transfer, the dyadic upper and lower bounds, and the coloring for the interval through $11$. The axiom audits reported only `propext`, `Classical.choice`, and `Quot.sound`.
