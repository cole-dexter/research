# Alternating block sums of decimal powers and a correction to A386609

[Download the PDF](alternating-decimal-block-sums.pdf) · [LaTeX source](alternating-decimal-block-sums.tex)

**arXiv manuscript copy (Cole Dexter)** · [PDF](arxiv/alternating-decimal-block-sums.pdf) · [LaTeX source](arxiv/alternating-decimal-block-sums.tex)

**Co-authors and owners** Cole Dexter and GPT 6.2 Astra

November 28, 2026

**Abstract.** The table for Pieter Post's OEIS sequence A386609 gives 3 at index 1000. We prove that the correct value is 0. The proposed exponent gives an alternating block sum of 10, and no exponent gives 1000. The same digit identity produces an infinite family of exceptions to the suggested existence pattern. An exact audit of 2,002 published entries in A386609 and its three-digit companion finds one discrepancy. [A386609](https://oeis.org/A386609) · [A390112](https://oeis.org/A390112)

## The correction

For a block base $B\ge2$, write $m=\sum_{j=0}^q d_jB^j$ with $0\le d_j<B$. Define

$$S_B(m)=\left|\sum_{j=0}^q(-1)^j d_j\right|,$$

with $S_B(0)=0$. A386609 uses $B=100$. Its value $a(n)$ is the least integer $b\ge2$ with $S_{100}(n^b)=n$, or 0 if no such exponent exists. The published table contains the row `1000 3`. [Definition](https://oeis.org/A386609) · [Table](https://oeis.org/A386609/b386609.txt)

**Theorem.** Let $w\ge1$ and $e\ge0$ be integers. Then

$$S_{10^w}(10^e)=10^{e\bmod w}.$$

**Proof.** Write $e=wq+r$, with $0\le r<w$. Since $10^r<10^w$, the factorization $10^e=10^r(10^w)^q$ is already a base-$10^w$ expansion. Its sole nonzero digit is $10^r$ in position $q$. The signed sum is $(-1)^q10^r$, proving the formula.

For $n=1000=10^3$, put $e=3b$ and $w=2$. The remainder of $3b$ modulo 2 is the parity of $b$. Thus $S_{100}(1000^b)$ is 1 for even $b$ and 10 for odd $b$. In particular, the cube $1\,000\,000\,000$ splits into the two-digit blocks $10\mid00\mid00\mid00\mid00$ and gives 10. Every $b\ge2$ therefore fails the defining equation, proving **$a(1000)=0$**.

More generally, take $n=10^t$ with $t\ge w$. For every $b$, the theorem gives $S_{10^w}(n^b)\le10^{w-1}<n$. Whenever $w\nmid t$, this input falls outside the positive powers of the block base. For each $w\ge2$, the exponents $t=wq+1$ with $q\ge1$ give infinitely many such exceptions. At width three, the first of this family is $n=10000$. Before this work, GitHub contributor `npnelson` submitted the base-1000 argument at that input for A390112. [Earlier A390112 proof](https://github.com/lefttosolve2/open-math-agents/pull/46640)

## Verification

The Lean 4.33.1 proof uses the standard library. The theorem `alternating_ofDigits` identifies the quotient-and-remainder implementation with the alternating sum of any digit list in range. Theorems `decimal_power`, `A386609_cube`, and `A386609_no_exponent` establish the general identity, the cube calculation, and the strict bound for every exponent. [Lean source](../proofs/oeis-a386609.lean)

We independently checked the published tables through index 1000, including the minimality of every listed positive exponent. Since $B\equiv-1\pmod{B+1}$, any qualifying exponent satisfies $n^b\equiv n$ or $n^b\equiv -n\pmod{B+1}$. For a listed positive exponent, we test these necessary congruences from $b=2$ up to that exponent. For each surviving candidate, GMP computes the exact integer power and the program sums its decimal blocks. The theorem handles nonexistence for the decimal powers at or above the block base.

| Table | Indices | Verified positive minima | Verified listed zeros | Discrepancies |
|---|---|---:|---:|---|
| A386609 | 0–1000 | 999 | 1 | Index 1000 lists 3 and should list 0 |
| A390112 | 0–1000 | 1000 | 1 | 0 |

The following commands reproduce the audit from the repository root with Lean 4.33.1, a C11 compiler and GMP. The width-two auditor returns exit status 1 for the documented discrepancy. The width-three auditor returns 0. The audit program records SHA-256 checksums for both November 28 table snapshots. [Audit source and checksums](../checks/oeis-a386609.c) · [A386609 table](https://oeis.org/A386609/b386609.txt) · [A390112 table](https://oeis.org/A390112/b390112.txt)

```sh
lean -DwarningAsError=true proofs/oeis-a386609.lean
cc -std=c11 -O2 -Wall -Wextra checks/oeis-a386609.c -lgmp -o /tmp/a386609-audit
curl -fsSL https://oeis.org/A386609/b386609.txt -o /tmp/b386609.txt
curl -fsSL https://oeis.org/A390112/b390112.txt -o /tmp/b390112.txt
/tmp/a386609-audit 2 /tmp/b386609.txt
/tmp/a386609-audit 3 /tmp/b390112.txt
```
