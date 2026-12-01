# A marginal-purity test on the pair-traceless slice

Cole Dexter and GPT 6.2 Astra · Supporting note to the [four-copy Werner investigation](../four-copy-werner.md)

Suppose $C$ has two equal nonzero singular values. By scaling write $C=AB^*$ for isometries $A,B:\mathbb C^2\to(\mathbb C^3)^{\otimes4}$, so $\|C\|_F^2=2$. Introduce an auxiliary qubit $Q$ and unit vectors $a=2^{-1/2}\sum_{j=0}^1 |j\rangle_Q A|j\rangle$, $b=2^{-1/2}\sum_j|j\rangle_Q B|j\rangle$. Their qubit marginals both equal $I/2$. Write $a_X,b_X$ for their reduced density matrices, $m_X=\operatorname{Tr}(a_X b_X)$ and $\tau=(|a\rangle\langle a|+|b\rangle\langle b|)/2$. For a subset $S$ of the physical sites, $\|\operatorname{Tr}_S C\|_F^2=4m_{QS}$, by the pure-state identity $\|\operatorname{Tr}_X|a\rangle\langle b|\|_F^2=m_X$. Assume all six pair traces vanish. Then $m_{Qij}=0$, the endpoint expectation is $2-2\sum_i m_{Qi}$, and the conjectured bound is $\sum_i m_{Qi}\le1$. Mishra and Senthilkumar formulated the general exclusive-click conjecture, and gave its relation to this slice. [Four-replica notes, §5](https://github.com/anshM123/werner-npt-research/blob/cdbaf899902c0541e652c70451ea8f355e5208be/four-replica-notes/NOTES.md#L393-L429)

**Purity bound.** With all norms below Frobenius, one has
$$
\sum_i m_{Qi}\ \le\ \frac12\sum_i\operatorname{Tr}(\tau_i^2)
  +\frac18\sum_{i<j}\|a_{ij}-b_{ij}\|^2
  -\frac14\sum_i\|a_{Qi}-b_{Qi}\|^2 .
$$
In particular the desired inequality holds if the six corresponding physical pair marginals of $a$ and $b$ agree and the average purity of the four $\tau_i$ is at most $1/2$. If every $\tau_i=I/3$ and the corresponding pair marginals agree, the upper bound on the sum is $2/3$.

**Proof.** For any set $S$ of physical sites put $K_S=\tau_{QS}-(I_Q/2)\otimes\tau_S$, and write $p_S=(\operatorname{Tr}a_S^2+\operatorname{Tr}b_S^2)/2$. Purify $\tau$ by a reference qubit $R$, as $(|0\rangle_R a+|1\rangle_R b)/\sqrt2$. For a partition of the physical sites into $ij$ and $kl$, the reduced state on $Rkl$ is block diagonal because its transition block $\operatorname{Tr}_{Qij}|a\rangle\langle b|$ vanishes. Its purity is $p_{kl}/2$. By complementary purities in a pure state, $\operatorname{Tr}\tau_{Qij}^2=p_{kl}/2$, giving
$$
\|K_{ij}\|^2=(2p_{kl}-p_{ij}-m_{ij})/4 .
$$
The orthogonal components $K_i\otimes I_j/3$ and $I_i/3\otimes K_j$ of $K_{ij}$ have total squared norm $(\|K_i\|^2+\|K_j\|^2)/3$. Indeed each $K_i$ has zero partial trace over site $i$, since $\tau_Q=I/2$, and the single-site partial traces of $K_{ij}$ give $K_i,K_j$. Sum over the six pairs. Each singleton occurs three times and complementary pairs permute the terms $p_{kl}$, so
$$
\sum_i\|K_i\|^2\le \sum_{i<j}\|K_{ij}\|^2
 =\tfrac18\sum_{i<j}\|a_{ij}-b_{ij}\|^2 .
$$
Finally $m_{Qi}=\|K_i\|^2+\tfrac12\operatorname{Tr}\tau_i^2-\tfrac14\|a_{Qi}-b_{Qi}\|^2$. This proves the bound.

A finite example uses the nine physical words $w(x,y)=(x,y,x+y,x-y)$ over $\mathbb F_3$ and $\omega=e^{2\pi i/3}$. Take
$$
 a=18^{-1/2}\sum_{x,y} (|0\rangle+\omega^x|1\rangle)|w(x,y)\rangle,\qquad
 b=18^{-1/2}\sum_{x,y}\omega^y (|0\rangle-\omega^x|1\rangle)|w(x,y)\rangle .
$$
Every choice of two physical coordinates determines $(x,y)$. The corresponding pair reductions agree and equal $I/9$, the six pair traces vanish, and the four overlaps $m_{Qi}$ are $0,1/6,1/6,1/6$. Direct partial traces over the Eisenstein integers check these identities. The general equal-singular case without the purity hypothesis remains open.

## Limitation of the two-replica swap test

A test using the two-replica swap moments, positivity of their joint outcomes and positivity after transposition across the parties allows $\sum_i m_{Qi}=4/3$. Here is a finite certificate for this relaxation. For a particular $k$-element physical subset $S$ assign the symmetric moments
$$
(m_S)_{k=0}^4=(1,5/12,1/4,0,0),\qquad
(m_{QS})_{k=0}^4=(1/2,1/3,0,0,0).
$$
On the two copies of each local space let $F$ denote swap. An invariant state $Y$ with these moments is given by a mixture of the normalized joint swap-sign projectors, distributing the mass uniformly over placements of $j$ negative physical signs. Its partial transpose on one entire party is diagonal in the normalized maximally entangled projectors and their complements, because $F^\Gamma=dP_d$ in local dimension $d$. The table gives the total masses for each count, summing to one separately in the swap and Bell descriptions.

| Auxiliary outcome | $j=0$ | $j=1$ | $j=2$ | $j=3$ | $j=4$ |
|---|---:|---:|---:|---:|---:|
| positive qubit swap, $j$ negative qutrit swaps | $3/16$ | $3/8$ | $3/16$ | $0$ | $0$ |
| negative qubit swap, $j$ negative qutrit swaps | $7/96$ | $1/12$ | $0$ | $1/24$ | $5/96$ |
| no qubit Bell hit, $j$ qutrit hits | $7/12$ | $0$ | $1/6$ | $0$ | $0$ |
| qubit Bell hit, $j$ qutrit hits | $1/36$ | $2/9$ | $0$ | $0$ | $0$ |

Expanding $\prod (I\pm F)/2$ gives the first two rows. Expanding products of $P_d$ and $I-P_d$ and transposing gives the final two. Thus both $Y$ and $Y^\Gamma$ are positive. The assigned moment $m_Q=1/2$ has the required scalar value for the flat qubit marginals, and all six pair-vanishing conditions hold at the level of these moments. Their nonnegativity alone does not produce the pure isometries $a,b$ required in the physical problem. [Exact standard-library checker](../../checks/four-copy-werner/first-loss/check_pair_marginals.py)
