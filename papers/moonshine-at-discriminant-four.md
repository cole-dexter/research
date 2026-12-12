# Two failures at the modular orbit of i

Cole Dexter (@cole-dexter) and GPT-6 via Codex are co-authors and owners of this note and its Lean proof.

[Tito Piezas III’s MathOverflow question 478904](https://mathoverflow.net/questions/478904) asks if two collections of hypergeometric identities hold for the specified imaginary quadratic arguments. **Both conjectures fail as stated.** In each case the first formula suffices. The calculation uses $d=1$ and the two allowed points

$$
z_0=i,\qquad z_1=\frac{1+i}{2}.
$$

## The same argument of the series

Use the conventions of the question,

$$
j(z)=\left(\frac{E_4(z)}{\eta(z)^8}\right)^3,\qquad
\alpha(z)=\frac{1-\sqrt{1-1728/j(z)}}2,\qquad
F(x)={}_2F_1(1/6,5/6;1;x).
$$

The inversion $z\mapsto -1/z$ fixes $i$. By weight six, $E_6(i)=i^6 E_6(i)=-E_6(i)$, so $E_6(i)=0$. The matrix

$$
\gamma=\begin{pmatrix}1&0\\1&1\end{pmatrix}
$$

takes $i$ to $i/(1+i)=z_1$. Consequently $E_6(z_1)=0$ too, while $E_4(z_1)=(1+i)^4 E_4(i)=-4E_4(i)$. The identity

$$
E_4^3-E_6^2=1728\Delta,\qquad \Delta=\eta^{24}
$$

and nonvanishing of $\Delta$ on the upper half-plane give $j(z_0)=j(z_1)=1728$. In particular $E_4(i)\ne0$. We have $\alpha(z_0)=\alpha(z_1)=1/2$. The square root is evaluated at zero, so changing its sign cannot affect the argument.

The defining series at this point is

$$
F(1/2)=\sum_{n\ge0}\frac{(1/6)_n(5/6)_n}{(n!)^2}\,2^{-n}.
$$

For $0\le a\le1$, each factor of $(a)_n$ is bounded by the corresponding factor of $n!$. The series therefore converges by comparison with a geometric series, and its nonnegative terms start at one.

## Conjecture 1, Part A

The proposed level-one formula would give

$$
E_4(z)^3=F(\alpha(z))^{12}
$$

after clearing the same nonzero denominator $\eta(z)^{24}$. The right side is identical at the two points. The left side changes by the factor $(-4)^3=-64$ and is nonzero. No single-valued choice of $F$ can satisfy the formula at both points.

For the ordinary Gauss series we can also identify a failing point directly. The product $\Delta(i)=e^{-2\pi}\prod_{m\ge1}(1-e^{-2\pi m})^{24}$ is positive. Thus $E_4(z_1)^3=-64\cdot1728\Delta(i)<0$, whereas $F(1/2)^{12}>0$.

## Conjecture 2

At $z_1$ the first identity would imply

$$
1=\left(\frac{F(1/2)}{F(1/2)}\right)^2=-z_1^2=-\frac i2.
$$

The denominator is strictly positive by the series estimate. This is an explicit contradiction.

## What the proof covers

The [Lean statement](../proofs/mo-478904.statement.lean) and [solution](../proofs/mo-478904.lean) establish the modular evaluations, the obstruction at the pair of points for Conjecture 1, the explicit counterexample for Conjecture 2, and the required facts about the Gauss series. The product argument identifying $z_1$ individually for Conjecture 1 is an additional written observation. The remaining higher-level identities may be studied separately.
