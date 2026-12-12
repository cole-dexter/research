# A shorter proof of Barker’s formulas for A301483

Cole Dexter ([@cole-dexter](https://github.com/cole-dexter)) and GPT-6 via Codex co-authored and own this revision. Fable 5.2 assisted with the earlier attempt in [PR #72594](https://github.com/lefttosolve2/open-math-agents/pull/72594).

For [OEIS A301483](https://oeis.org/A301483), Colin Barker conjectured both a recurrence and a generating function. The revised Lean proof uses **1,519 counted characters**, down 1,073 (41.4%) from the 2,592-character comparison proof and 3,176 from the original PR. The repository’s `prooflen.py` excludes comments and whitespace. This is a local comparison. Upstream acceptance is unconfirmed.

## The key bound

Put $c=\sqrt[3]{2}$ and $r=1/(c-1)=1+c+c^2$. Define $b_0=1$, $b_1=3$, $b_2=11$ and

$$b_{n+3}=3b_{n+2}+3b_{n+1}+b_n-1.$$

The revision replaces a quadratic decay estimate with a direct bound on consecutive rounding errors $e_n=rb_n-b_{n+1}$. Since $c^3=2$, these errors satisfy

$$e_{n+2}=1-Ae_{n+1}-De_n,\qquad A=c+c^2-2,\quad D=c-1.$$

The bounds $1.259<c<1.26$ give $0.8<A<0.85$ and $0<D<0.26$. The first pair of errors lies in $(0,1)^2$ and has sum below $3/2$. For any such pair $(x,y)$, the next error $z=1-Ay-Dx$ is below one and positive because

$$Ay+Dx<0.59y+0.26(x+y)<0.98.$$

Also $y+z=1+(1-A)y-Dx<1.2$. Thus the same bounds hold for $(y,z)$, proving $\lfloor rb_n\rfloor=b_{n+1}$ for every $n$.

## Consequences

With $a_0=0$ and $a_{n+1}=b_n$, subtracting successive recurrences for $b$ gives $a_n=4a_{n-1}-2a_{n-3}-a_{n-4}$ for $n\ge5$. Comparing coefficients, including the initial terms $0,1,3,11,42$, yields

$$\sum_{n\ge0}a_n X^n=\frac{X(1-X-X^2)}{(1-X)(1-3X-3X^2-X^3)}.$$
