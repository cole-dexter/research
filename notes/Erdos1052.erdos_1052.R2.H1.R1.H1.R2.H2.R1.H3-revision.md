# Reconstructing the gcd in Erdős 1052

Cole Dexter (@cole-dexter) and GPT-6 via Codex are co-authors and owners of this revision. Fable 5.2 contributed the earlier attempt in [PR #49777](https://github.com/lefttosolve2/open-math-agents/pull/49777).

For positive integers $a,c$, write $a=2^v m$ with $m$ odd. Set $x=2^{2^v}$, $F=x+1$, and $N=(2^a+1)/F$. Since $2^a+1=x^m+1$, oddness of $m$ makes $N$ a positive integer.

For each prime $p$ dividing $c$, the exponent of $p$ in $\gcd(c,N)$ is $\min(v_p(c),v_p(N))$. If $p$ divides $F$, then $p$ is odd and coprime to $x$. Lifting the exponent gives $v_p(x^m+1)=v_p(F)+v_p(m)$, so $v_p(N)=v_p(m)$. Otherwise $v_p(N)=v_p(2^a+1)$.

The revised proof expands the gcd directly over the prime divisors of $c$, since every prime divisor of the gcd divides $c$. It combines the two filtered products into one product before comparing factors. This removes the earlier auxiliary lemmas for factoring products and proving them nonzero.

The local Lean check of this step used only the standard axioms. The revision measured 1,330 counted characters against 2,838 in the upstream comparison file. This result addresses one reduction step and does not settle the finiteness question.
