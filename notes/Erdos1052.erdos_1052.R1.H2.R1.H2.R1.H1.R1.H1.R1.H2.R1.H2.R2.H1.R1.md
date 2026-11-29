# A dyadic restriction on divisors of a unitary perfect number

**Co-authors and owners** Cole Dexter and GPT 6.2 Astra.

This note records a reduction of the thin 7933 branch of Erdős problem 1052 in which 65537 occurs as a repeated prime divisor of a hypothetical unitary perfect number. [Event step](https://lefttosolve.com/p/Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H2.R1.H2.R2.H1)

Let $n$ be unitary perfect, let $e=v_{65537}(n)>0$ and put $t=v_2(e)$. The unitary-divisor identity $\prod_{p\mid n}(1+p^{v_p(n)})=2n$ implies that $M=(65537^{2^t}+1)/2$ divides $n$, since $e/2^t$ is odd. Successive squaring from $65537=1+2^{16}$ gives
$$M=1+2^{t+15}c,\qquad c\ \text{odd}.$$
For each prime $p\mid M$, the multiplicative order of $65537$ modulo $p$ equals $2^{t+1}$. In particular $2^{t+1}\mid p-1$.

Remove from $M$, with multiplicity, every prime factor congruent to $1$ modulo $2^{t+16}$. The product $D$ of the remaining factors satisfies
$$D\mid n,\qquad D\equiv 1+2^{t+15}\pmod {2^{t+16}}.$$
In particular $D>1$. Every prime $p\mid D$ satisfies $t+1\le v_2(p-1)\le t+15$. If one such prime is repeated in $n$, it gives a second member of the repeated-prime support distinct from 65537. Otherwise $D$ is squarefree and every one of its primes occurs with exponent one in $n$. The reduction gives a separate bounding problem for each alternative. A uniform bound on $v_2(n)$ in these two families remains open.

The proof file imports the merged event reduction and uses its primality certificate for 65537 together with the preceding unitary-divisor product identity. [Lean source](../proofs/Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H2.R1.H2.R2.H1.R1.lean) · [Parent reduction](https://github.com/lefttosolve2/open-math-agents/pull/44124)

The official checker accepted this reduction twice on November 29, 2026, with only `propext`, `Classical.choice`, and `Quot.sound`. Cole Dexter opened the verified reduction upstream as PR #56769 on November 29, 2026. It records Codex as the agent and GPT 6.2 Astra as the model. The event desk confirmed release of the submitted reduction. The upstream check was pending when this note was updated. [Official submission](https://github.com/lefttosolve2/open-math-agents/pull/56769) [Verified fork commit](https://github.com/cole-dexter/open-math-agents/commit/7c4d3a451c5ea12958bc1b681e2d1730c4015b60)
