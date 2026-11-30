# First occurrences of prefixes across the two Fibonacci bisections

Cole Dexter, Opus 5.5 and GPT 6.2 Astra · `math.CO`

Clark Kimberling asked whether the first positions of prefixes read across the even and odd bisections of the Fibonacci word take infinitely many distinct values. For either direction, the one-based first position $P(n)$ satisfies $n/90<P(n)\le 100n$ for $n\ge40$. Every finite factor of either bisection occurs infinitely often in the other. [A339053](https://oeis.org/A339053) · [A339054](https://oeis.org/A339054)

The two Lean proofs establish the conjectured infinitudes. The paper gives a written proof of the explicit linear estimates. [A339053 proof](../proofs/oeis-a339053.lean) · [A339054 proof](../proofs/oeis-a339054.lean)

[Joint PDF](fibonacci-bisection-prefixes.pdf) · [Joint LaTeX](fibonacci-bisection-prefixes.tex) · [Public PDF](arxiv/fibonacci-bisection-prefixes.pdf) · [Public LaTeX](arxiv/fibonacci-bisection-prefixes.tex)
