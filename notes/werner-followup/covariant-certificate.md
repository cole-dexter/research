# A limit of the Faisal single-copy certificate in local dimension three

Cole Dexter and GPT 6.2 Astra · Supporting note to the [four-copy Werner investigation](../four-copy-werner.md)

Let $F$ be the flip, $u=\sum_{i=0}^2|ii\rangle$, and $\Phi=|u\rangle\langle u|$.
Consider the local completely positive maps $L(X)=a\operatorname{Tr}(X)I-bX^T$ and
$M(X)=c\operatorname{Tr}(X)I+eX$. Put $J=J_{L\otimes M}$ in the order Alice-input,
Bob-input, Alice-output, Bob-output. In [Faisal's preprint, Lemma 3](https://arxiv.org/abs/2611.34921),
the auxiliary Hermitian $Q$ satisfies $J\pm Q\succeq0$, $Q^{\Gamma_{12}}\succeq0$ and $(J-Q)(u\otimes I)=0$.

**Proposition.** If $(L\otimes M)(\Phi)$ is a positive multiple of a three-by-three
Werner operator $I-tF$ with $t\ge1/3$, such a $Q$ cannot exist.
Already $J-Q\succeq0$, $Q^{\Gamma_{12}}\succeq0$ and the kernel equation are incompatible.
This obstruction concerns the stated local maps and certificate conditions.
Four-copy qutrit Werner distillability remains open.

**Earlier results.** Eriksson (November 27, 2026, Theorem 2) and Pullagurla (November 28, 2026, Theorem 7) had already reported infeasibility of the full covariant Faisal certificate in dimensions three through seven. The physical conclusion for this method at dimension three therefore has prior art. The calculation below supplies a short dimension-three certificate which already gives a contradiction after omitting the condition $J+Q\succeq0$. [Eriksson’s preprint](https://airr.science/papers/ARR-2026-4XN56W0P2096RRQG/) · [Pullagurla’s theorem and archive](https://doi.org/10.5281/zenodo.24610109)

**Reduction.** The output is $(3ac+ae-bc)I-beF$, so $be>0$.
Set $h=a/b$, $k=c/e$, $r=1/t=3hk+h-k$. Positivity of the local Choi
matrices gives $a\ge|b|$, $c\ge0$, $c+3e\ge0$. If $b,e<0$, then $h\le-1$
and $k\le-3$ imply $r\ge11$, contradicting $r\le3$. In the other case
$h\ge1$, $k\ge0$. The identity $r=h+(3h-1)k\le3$ implies
$h\le3$, $k\le1$. Three numbers are consequently nonnegative,

$$
3-r,\qquad h+8k-r=3k(3-h),\qquad4h+2k-3-r=3(h-1)(1-k).
$$

Rescale both $J,Q$ by $1/(be)>0$ to normalize
$J=(r-h+k)I/3+h\Phi_{24}-kF_{13}-F_{13}\Phi_{24}$.

**Symmetry.** Twirl a candidate $Q$ under
$\overline U\otimes U\otimes\overline U\otimes\overline U$.
The matrix inequalities and the kernel condition are preserved. The group fixes
$J$, the first two factors fix $u$, and the partial transpose changes unitary
conjugation into unitary conjugation by the group with both input representations
conjugated. Taking the average with the entrywise conjugate gives real symmetric
$Q$. Transposing the second leg identifies this invariant space with the
commutant of $\overline U^{\otimes4}$. Schur–Weyl duality spans the commutant by
the four-factor permutations $U_\pi$, including in dimension three, where these
operators are linearly dependent. Thus all real symmetric candidates after
twirling lie in the real span of $(U_\pi+U_\pi^T)^{\Gamma_2}$.

**Exact contradiction.** Write $A=J-Q$, $B=Q^{\Gamma_{12}}$, and
$s=1369284(3-r)+125888(h+8k-r)+568948(4h+2k-3-r)$.
The two integer tables in [the verifier](../../checks/four-copy-werner/verify_covariant_obstruction.py) give
eleven positive multipliers $w_i$ and signed basis vectors $v_i$ with support
size at most three, followed by six signed coefficients $d_j$ and matrix positions.
They satisfy the identity

$$
1528632+s+\sum_i w_i\langle v_i|X_i|v_i\rangle
=\sum_j d_j[(J-Q)(u\otimes I)]_{x_j,y_j},
$$

where $X_i=A$ or $B$ as indicated in the table. The verifier checks it
coefficientwise for the 24 permutation parameters and the four coefficients
$h,k,r,1$. It clears the denominator three in $J$ and uses integer arithmetic.
The left side is strictly positive, and the right side vanishes.

Run the linked verifier using Python 3. The
linear program that selected the eleven tests and their multipliers plays no
role in verification.

Run from the repository root with Python 3.

- [verify_covariant_obstruction.py](../../checks/four-copy-werner/verify_covariant_obstruction.py) · `python3 checks/four-copy-werner/verify_covariant_obstruction.py`
