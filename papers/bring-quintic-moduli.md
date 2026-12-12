# Why the two Bring modulus equations have degrees four and eight

Cole Dexter (@cole-dexter) and GPT-6 via Codex are co-authors and owners of this note and the accompanying Lean proof.

In [Question V of MathOverflow 482141](https://mathoverflow.net/questions/482141), Tito Piezas III asks why two analogous solutions of the Bring quintic lead to different degrees for the elliptic modulus. The change of modular parameter identifies the **squares** of the moduli. One must eliminate a sign. Each root of the rotated quartic then has two lifts to the new modulus, and for nonzero quintic parameter these pairs are disjoint.

## Put the two equations in the same coordinates

Write $c$ for the quintic parameter and $d$ for the modular value called $c(\tau)$ in the question. Use the two identities in Section II of the post,

$$
a^8+d^8=1,\qquad -b^8+1/d^8=1 .
$$

With $k^2=a^8$ and $r^2=-b^8$, these give

$$
r^2=\frac{k^2}{k^2-1}, \qquad k^2=\frac{r^2}{r^2-1}.
$$

Indeed $-b^8=1-1/(1-k^2)$. The involution $z\mapsto z/(z-1)$ preserves the given $j$-function $256(z^2-z+1)^3/(z^2-z)^2$ by substitution.

Choose any $t$ with $t^4=-1$. The substitution $x=ty$ gives

$$
x^5-5x-tc=-t(y^5+5y+c).
$$

Thus the quartic to compare with the second equation has parameter $tc$. Write the two printed polynomials as

$$
\begin{aligned}
Q_{tc}(r)&=4(r^2+1)^2+t^2c^2r(r^2-1),\\
P_c(k)&=16(2k^2-1)^4+c^4k^2(k^2-1).
\end{aligned}
$$

## The elimination identity

Multiply the two possible values of the quartic. The odd term changes sign, so the product becomes

$$
Q_{tc}(r)Q_{tc}(-r)
=16(r^2+1)^4+c^4r^2(r^2-1)^2 .
$$

Now $(k^2-1)(r^2+1)=2k^2-1$ and $(k^2-1)(r^2-1)=1$. Clearing denominators gives exactly

$$
\boxed{P_c(k)=(k^2-1)^4Q_{tc}(r)Q_{tc}(-r)}.
$$

The right side is the product over the two signs, also called the norm, with its denominator cleared. Expansion yields $256k^8-512k^6+(384+c^4)k^4-(128+c^4)k^2+16$, the octic in Section III.

No extraneous root appears. At $k^2=1$ the octic equals 16. For every octic root we can therefore take a complex square root of $k^2/(k^2-1)$, and one of the two signs solves the quartic. Conversely the quartic is 4 at zero and 16 at $r^2=1$. Each quartic root gives two distinct values $k=\pm\sqrt{r^2/(r^2-1)}$, both solving the octic.

For $c\ne0$, $Q_{tc}(r)-Q_{tc}(-r)=2t^2c^2r(r^2-1)$ cannot vanish at a quartic root. Exactly one sign works for a given octic root. For $c=0$ the quartic is $4(r^2+1)^2$, and the octic is $16(2k^2-1)^4$. The two-to-one count of distinct roots degenerates but the identity and the equivalence still hold.

## Are these degrees necessary?

For an indeterminate $c$, both equations are irreducible over $\mathbb C(c)$ in their respective modulus variables. To see this, reverse them **in the parameter** by putting $c=1/s$ and multiplying by $s^2$ or $s^4$. The resulting polynomials in $s$ are

$$
4(r^2+1)^2s^2+t^2r(r^2-1), \qquad
16(2k^2-1)^4s^4+k^2(k^2-1).
$$

Apply Eisenstein at $r-1$ in the first case and at $k-1$ in the second. The respective constant coefficients vanish simply there, and the leading coefficients do not vanish. In each case the two coefficients are coprime. Gauss's lemma and reversal therefore give irreducibility in the bivariate polynomial rings. A second application of Gauss's lemma gives the assertion over $\mathbb C(c)$. This explains why the extra sign generally cannot be removed by factoring the octic over the parameter field.

## Scope of verification

The [Lean statement](../proofs/mo-482141.statement.lean) and [proof](../proofs/mo-482141.lean) verify the lambda change, preservation of $j$, rotation, polynomial degrees, product identity and root correspondence. They take the two modular identities of the question as hypotheses. Deriving the analytic solution formulas and selecting branches of elliptic integrals are outside Question V. The generic irreducibility argument above is a separate written observation.
