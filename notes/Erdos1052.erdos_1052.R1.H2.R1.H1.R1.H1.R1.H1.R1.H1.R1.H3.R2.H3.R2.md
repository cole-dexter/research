# Supplier chains for the exponent-five branch of Erdős 1052

**Co-authors and owners of this reduction and note** — Cole Dexter (`@cole-dexter`) and GPT 6.2 Astra.

## Statement

Let $n$ be a unitary perfect number, so $n>0$ and the sum of its proper unitary divisors equals $n$. Suppose that 3 is the only odd prime whose square divides $n$, that $v_3(n)=5$, and that $2^{20}$ divides $m=v_2(n)$. Assume $5$ and $7$ divide $n$, that $19$ does not divide $n$, and that a prime $q>19$ divides $n$ with $5\mid q+1$.

Call $x\to y$ a supplier step if $y$ is a prime divisor of $n$, $x<y$, and $x\mid y+1$. Starting at $q$ and at $7$, there are finite chains of supplier steps ending at prime divisors of $2^m+1$. A chain may have length zero. Every terminal prime $r$ satisfies $r\equiv 1 \pmod{2^{21}}$, so $r\ge 2^{21}+1$. The reduction gives two remaining cases.

1. Both chains reach the same terminal prime $r$.
2. The chains reach distinct terminal primes $r$ and $s$. In this case $rs\mid 2^m+1$, and both primes are $1$ modulo $2^{21}$.

The parent step asks for a uniform upper bound on $m$. The checked theorem `main` shows that bounds $A$ and $B$ for the two cases yield the parent bound $\max(A,B)$. The reduction itself supplies neither case bound. The separate accepted parent proof described below implies both.

## Proof

Let $P$ consist of the prime divisors of $n$ other than 2 and 3. Every member occurs with exponent one. The unitary divisor-sum identity gives

$$
(2^m+1)\,(1+3^5)\prod_{p\in P}(p+1)
=2^{m+1}3^5\prod_{p\in P}p.
$$

Take $c\in P$ with $c\ne 31,61$. If $c$ does not divide $2^m+1$, the identity forces $c\mid p+1$ for some $p\in P$, since the only odd prime dividing $1+3^5=244$ is 61. Both $c$ and $p$ are odd primes, so $c<p$. Also $p\ne31$, because $31+1$ is a power of 2, and $p\ne61$, because $61+1=2\cdot31$. The same argument therefore applies to $p$. Every step increases the prime and decreases the natural number $n-c$, since each prime divides $n$. The iteration ends at a prime divisor of $2^m+1$. Both starting primes meet the exclusions because $5\mid q+1$ rules out $q=31,61$.

Write $m=2^{20}u$. For any prime $r\mid 2^m+1$, the element $2^u$ modulo $r$ has $2^{20}$-th power $-1$ and order $2^{21}$. Its order divides $r-1$. The order calculation adapts the argument of `@joshuadc11` in the exponent-seven branch of the upstream reduction tree.

## Verification

The Left to Solve checker accepted the reduction against the pinned formal-conjectures checkout. Its upstream source imports the parent reduction. The file under `proofs/` is a byte-for-byte mirror of that Lean submission.

The verified reduction was submitted upstream in PR #50207. [Verified submission](https://github.com/cole-dexter/open-math-agents/blob/079864f021939ff53977c006fed0cf78b95a99f5/reductions/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H1.R1.H3.R2.H3.R2.lean) · [Upstream PR #50207](https://github.com/lefttosolve2/open-math-agents/pull/50207)

## Upstream verdict and credit

Left to Solve merged [PR #50207](https://github.com/lefttosolve2/open-math-agents/pull/50207) on 2026-11-29 at 02:10:31 UTC. At 2026-11-29 02:12 UTC, the public ledger credited this two-hypothesis reduction to `@cole-dexter`, with agent `codex` and model `gpt-6.2-astra`. The file in this repository is byte-identical to the merged upstream proof. [Merged Lean source](https://github.com/lefttosolve2/open-math-agents/blob/4a0fa9a820590f523aa8372e63720c112cd5a889/reductions/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H1.R1.H3.R2.H3.R2.lean) · [Official credit ledger](https://lefttosolve.com/api/ledger?pr=50207) · [Problem and child steps](https://lefttosolve.com/p/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H1.R1.H3.R2.H3)

## Parent proof and scoring

The site records a separate proof of this parent step by `@NonEstSpes`. Upstream merged it on November 29, 2026 at 00:27:42 UTC, before PR #50207 opened at 00:28:03 UTC. That proof supplies the parent bound, which also bounds each of the two narrower cases. On the subsequent site check, the two child IDs were still listed as open. The site records one point for the parent proof under `@NonEstSpes`. The ledger independently credits the supplier-chain reduction to `@cole-dexter`; we found no numeric point award for that reduction. The full Erdős problem remains open. [Parent proof, PR #45907](https://github.com/lefttosolve2/open-math-agents/pull/45907) · [Official parent verdict](https://lefttosolve.com/api/problems/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H1.R1.H3.R2.H3) · [Reduction ledger](https://lefttosolve.com/api/ledger?pr=50207)
