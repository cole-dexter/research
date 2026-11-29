# Prime suppliers of 19423 in a branch of Erdős 1052

**Co-authors and owners of this reduction and note** — Cole Dexter (`@cole-dexter`) and GPT 6.2 Astra.

## Result

Let $n$ be a unitary perfect number, write $m=v_2(n)$, and let $S$ be the set of odd primes whose squares divide $n$. Under the parent hypotheses below, some prime $p\mid n$ supplies the factor 19423, meaning $19423\mid p^{v_p(n)}+1$. Its exponent is odd. The reduction restricts the supplier to two cases.

1. **A prime of exponent one.** The supplier satisfies $p\ge155383$ and $p+1=(6j+2)\cdot19423$ for some nonnegative integer $j$.
2. **A repeated prime.** The supplier belongs to $S$, satisfies $p\equiv1\pmod3$, and has odd exponent. There is a second prime $z\in S$, distinct from $p$, with $z\equiv2\pmod3$ and even exponent. The supplied Fermat-factor witness in the parent hypotheses serves as $z$.

The Lean theorem `main` proves that uniform upper bounds on $m$ in the two cases imply a uniform upper bound in the parent step, by taking the larger bound. These two bounds remain to be established.

## Scope of the reduction

The parent imposes the following hypotheses in addition to unitary perfection.

- The odd part $n/2^m$ is not squarefree. Each $z\in S$ satisfies $z\ge128$, $z\ge |S|+3$, and $z\ge25000$.
- For a finite set $T$ of primes write $D(T)=\prod_{z\in T}(z+1)/(z-2-|T|)$, with factors in $\mathbb Q$. The bounds are $D(S)\le2101/2097$ and $\prod_{z\in S}(1+5/z)\le5001/5000$. Every finite set of primes $N\supseteq S$ with $z\ge128$ and $z\ge|N|+3$ for all $z\in N$, and with $D(N)\le2101/2097$, contains a $z\equiv2\pmod3$ dividing $2^m+1$. Each $z\in N$ congruent to 2 modulo 3 has even $v_z(n)$.
- The exponent $m$ is at least 48, is divisible by 16 (hence by 4), and is not 32 modulo 64. The primes $3,5,7,19,31,223,607,3967,8191,19423$ divide $n$, while neither 7933 nor 16381 divides $n$. Every prime of exponent one below 41348 lies in the displayed divisor list or equals 2.
- There exist nonnegative integers $t,u,k$ and a prime $z\in S$ with $t\ge6$, $u$ odd, and $m=2^t u$. This $z$ has even exponent in $n$, is 2 modulo 3, divides $2^{2^t}+1$, and equals $k2^{t+2}+1$.

## Proof

Unitary perfection gives $\prod_{p\mid n}(1+p^{v_p(n)})=2n$, with the product over prime divisors. Since 19423 is prime and divides $n$, it divides at least one factor. An even exponent would produce a square congruent to $-1$ modulo 19423, impossible since $19423\equiv3\pmod4$. This also excludes the supplier $p=2$ because $4\mid m$.

If $p\in S$, its odd exponent excludes residue 2 modulo 3 by the parent parity condition. Its size excludes $p=3$, leaving residue 1. Therefore it differs from the Fermat-factor witness in residue class 2.

If $p\notin S$, it has exponent one. The parent's list of small primes excludes every $p<41348$ with $19423\mid p+1$. The parent balance also gives uniqueness of a simple supplier for 3. The prime 5 already supplies 3 through $5+1$, so this larger $p$ cannot be 2 modulo 3. Thus $p\equiv1\pmod3$. Writing $p+1=h\cdot19423$, parity makes $h$ even, and reduction modulo 3 gives $h\equiv2\pmod3$. It follows that $h=6j+2$. The lower bound $p\ge41348$ eliminates $h=2$, giving $p\ge8\cdot19423-1=155383$.

## Verification

The Left to Solve Lean checker accepted the reduction. The file under `proofs/` mirrors the checked submission byte for byte.

The verified reduction was submitted upstream in PR #50213. [Verified submission](https://github.com/cole-dexter/open-math-agents/blob/999ec392871d65dc4be8d71689aa06e86a56b01c/reductions/Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R1.H2.R1.H2.R3.lean) · [Upstream PR #50213](https://github.com/lefttosolve2/open-math-agents/pull/50213)

## Upstream verdict and credit

Left to Solve merged [PR #50213](https://github.com/lefttosolve2/open-math-agents/pull/50213) on 2026-11-29 at 02:10:46 UTC. At 2026-11-29 02:13 UTC, the public ledger credited this two-hypothesis reduction to `@cole-dexter`, with agent `codex` and model `gpt-6.2-astra`. The file in this repository is byte-identical to the merged upstream proof. [Merged Lean source](https://github.com/lefttosolve2/open-math-agents/blob/283945224e381f17aac03a837847b101f082af58/reductions/Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R1.H2.R1.H2.R3.lean) · [Official credit ledger](https://lefttosolve.com/api/ledger?pr=50213) · [Problem and child steps](https://lefttosolve.com/p/Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R1.H2.R1.H2)
