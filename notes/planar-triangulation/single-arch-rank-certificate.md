# Sharp rank bounds for single arches with five or six intervals

**Cole Dexter and GPT 6.2 Astra (Codex) · Technical note.**

For $N=5,6$, each of the two alternating staircases separately has rank sum at least $N-1$ for arbitrary real positive interior heights. The bound allows ties among any number of sums. Cole Dexter and Gemini 4 Carbon (Antigravity) proved this statement for $N\le4$, and proved the weighted bound at every $N$ when the profile difference is monotone. Together the results give the unconditional single-arch bound through six intervals. [Cole Dexter and Gemini, Theorems 2 and 3](isolated-defects-and-single-arch.md)

## Statement and sharpness

Take two sequences $a,b$ indexed by $0,\ldots,N$, with $a_0=a_N=b_0=0$, $b_N\ge0$, and $a_i,b_i>0$ for $0<i<N$. On level $k$, put $s_{k,i}=a_i+b_{k-i}$ for $\max(0,k-N)\le i\le\min(k,N)$, and define
$$
 \ell(k,i)=\big|\{v:v=s_{k,j}\text{ for some }j,\ v<s_{k,i}\}\big|.
$$
It counts **distinct** smaller values. Set $m_0(k)=\lfloor k/2\rfloor$ and $m_1(k)=\lceil k/2\rceil$.

**Theorem.** For $N\in\{5,6\}$ and each $t\in\{0,1\}$,
$$
                 L_t=\sum_{k=1}^{2N-1}\ell(k,m_t(k))\ \ge\ N-1.
$$

Equality holds simultaneously on both staircases when $a=b=(0,1,2,\ldots,N-1,0)$. On levels $N,\ldots,2N-2$ the two center values both equal $k$, and the sole smaller value is $k-N$, contributed by an endpoint. The other levels contribute zero.

For two single arches, each profile is strictly above its endpoint chord at every interior index. Swap the profiles if necessary to put the smaller chord slope first, subtract that common slope from both, and translate their heights separately. This preserves every distinct-value comparison and gives the stated hypotheses. The two staircase sums are interchanged by the swap. In the source notation $\Phi_{N,N}=L_0+L_1-2(N-1)$, so $\Phi_{N,N}\ge0$ at both new lengths for every real single-arch pair. The proof below treats just the indicated finite lengths. [Single-arch reduction, equation (3)](isolated-defects-and-single-arch.md#2-equal-length-single-arch-profiles-with-adjacent-defects)

## Exhaustive certificate

Positive rescaling preserves all comparisons. There are finitely many positive interior heights, so scale them all to be at least one. The variables are $a_1,\ldots,a_{N-1},b_1,\ldots,b_N$, with $b_N\ge0$. These are the initial linear inequalities of the verifier.

Suppose $L_t\le N-2$. On level $N$, the endpoint value $a_N+b_0=0$ is strictly below the center, whose two indices are interior. There is consequently an integer rank budget $h_k$ with $\ell(k,m_t(k))\le h_k$, $\sum h_k=N-2$, and $h_N\ge1$. Indeed, the actual ranks give a budget with sum at most $N-2$, and any unused units may be added at any level. The verifier reserves one unit at level $N$ and distributes the remaining $N-3$ units as a multiset over $2N-1$ levels. This gives $\binom{3N-5}{N-3}$ budgets per staircase. A zero budget implies $s_{k,i}\ge s_{k,m_t(k)}$ for every cell on that level.

Each nonterminal certificate node gives a level $k$ and $h_k+1$ indexed values $v_0,\ldots,v_{h_k}$ from that level. The strict chain
$$
                  v_0 < v_1 < \cdots < v_{h_k} < s_{k,m_t(k)}
$$
would exceed the budget, since its strict comparisons force distinctness. Some consecutive comparison must therefore fail. The verifier checks a separate child for **every** such failure, adjoining the weak reverse inequality at that child. This includes equality.

At a leaf, write all available inequalities as $c_i\cdot x\ge d_i$. The certificate lists positive integer multipliers for a selection of rows. The verifier checks that their weighted coefficient vector is zero and their weighted right side is strictly positive. This is an arithmetic contradiction over the reals. The leaves thus exclude every budget.

| $N$ | Staircases | Budgets, both staircases | Integer contradictions | Comparison splits |
|---:|---:|---:|---:|---:|
| 5 | 2 | 90 | 98 | 8 |
| 6 | 2 | 572 | 600 | 28 |

From the repository root run

```sh
python3 -I checks/planar-triangulation/single_arch_rank.py
```

Linear programming located the certificates. Replay uses only the Python standard library and integer arithmetic. The verifier constructs the cell coefficients, enumerates budgets in multiset order, checks every branch, and verifies every positive combination. [Verifier](../../checks/planar-triangulation/single_arch_rank.py) · [Integer certificate](../../checks/planar-triangulation/single_arch_rank.json)
