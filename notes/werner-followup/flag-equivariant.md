# The signed flag is nonnegative for all equivariant three-copy filters

Cole Dexter and GPT 6.2 Astra · [Four-copy local flag](local-flag.md)

On each physical and logical qutrit let $\mathrm{SU}(2)$ fix the level $|0\rangle$ and act by its defining two-dimensional representation on $|1\rangle,|2\rangle$. Let $A,B$ be any two complex intertwiners from this logical qutrit to the tensor product of three such physical qutrits. They can be different and need not be isometries. The signed flag expectation is nonnegative for every pair $A,B$. This rules out a four-copy endpoint violation in this family. General filters remain outside the result.

## Signed form and multiplicities

Let $F$ exchange two qutrits and $W=(I-F/2)^{\otimes3}$. Write $a_i=A|i\rangle$ and $b_j=B|j\rangle$ for $i,j\in\{0,1,2\}$. Let $i\sim j$ mean that both indices are zero or both are nonzero. With $V=|00\rangle\langle00|+P\otimes P$ and $P=I-|0\rangle\langle0|$, the flag pairs the filtered physical operator $(A\otimes B)^*W(A\otimes B)$ with $V-F/2$. The value in these unnormalized conventions is

$$
\mathcal F(A,B)=\sum_{i\sim j}\langle a_i\otimes b_j,W(a_i\otimes b_j)\rangle
-\tfrac12\sum_{i,j}\langle a_i\otimes b_j,W(a_j\otimes b_i)\rangle .
$$

The distance between unrestricted helper states and states obtainable by physical filters is a separate question. [Helper-state examples and single-filter constraint](flag-activation.md)

Here is an integer basis $E_0,\dots,E_8$ for the coefficient space of the filters, with physical sites numbered $0,1,2$. Put $\epsilon_{ij}=|1_i2_j\rangle-|2_i1_j\rangle$ for $i<j$. All unspecified sites have value $0$. Each map kills the logical inputs omitted in its definition.

| Maps | Nonzero action |
|---|---|
| $E_0$ | $|0\rangle\mapsto|000\rangle$ |
| $E_1,E_2,E_3$ | $|0\rangle\mapsto\epsilon_{ij}$, with $(i,j)=(0,1),(0,2),(1,2)$, respectively |
| $E_4,E_5,E_6$ | $|b\rangle\mapsto|b_i\rangle$ at $i=0,1,2$, respectively, for $b=1,2$ |
| $E_7,E_8$ | $|b\rangle\mapsto\epsilon_{01}|b_2\rangle,\epsilon_{02}|b_1\rangle$, respectively, for $b=1,2$ |

To count the multiplicities, fix the subset of physical positions in the doublet. The empty subset contributes one scalar. Each pair contributes one scalar because $2\otimes2=1\oplus3$. Each singleton contributes one doublet. On all three positions $2\otimes2\otimes2=2\oplus2\oplus4$, giving two further doublets. The last two maps are independent, as seen already from their images of $|1\rangle$. The displayed intertwiners therefore span every copy of the two logical irreducibles. Their coefficients can be any complex numbers.

## An exact certificate on the coefficient spaces

Write $A=\sum_r x_r E_r$, $B=\sum_s y_s E_s$. Let $H$ be the $81\times81$ Hermitian coefficient matrix satisfying
$$
16\mathcal F(A,B)=(x\otimes y)^*H(x\otimes y).
$$
The scaling by $16$ replaces the three physical factors by $2I-F$ and the signed flag by $2V-F$. Thus all entries of $H$ are integers in the displayed basis. For an input contribution $a,b$, the entry of $H$ is obtained by pairing $E_r|a\rangle\otimes E_s|b\rangle$ against $(2I-F)^{\otimes3}$ on
$$
2\,\mathbf 1_{a\sim b}\,E_k|a\rangle\otimes E_l|b\rangle
-E_k|b\rangle\otimes E_l|a\rangle .
$$

The full matrix $H$ is indefinite. For instance its principal submatrix at $(0,4),(4,0)$ is $\left(\begin{smallmatrix}0&2\\2&0\end{smallmatrix}\right)$. In physical units each of the two off-diagonal spin contributions is $-\tfrac12(-\tfrac12)(\tfrac12)^2=1/16$. The negative eigenvector mixes the two coefficient spaces. Filters themselves supply products $x\otimes y$.

Let $e_{rs}$ be the standard coefficient vector, $v_{rs}=e_{rs}-e_{sr}$, and $R=\sum_{r<s}\lambda_{rs} v_{rs}v_{rs}^*$. Use the following eight coefficients, setting the rest to zero.

| $(r,s)$ | $(1,2)$ | $(1,3)$ | $(2,3)$ | $(4,5)$ | $(4,6)$ | $(5,6)$ | $(5,7)$ | $(6,8)$ |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| $\lambda_{rs}$ | 2 | 4 | 4 | 5 | 5 | 6 | 6 | 6 |

Then $R\succeq0$, and $S=(H-R)^{\Gamma_2}\succeq0$, where $\Gamma_2$ transposes the second **coefficient** factor. Explicitly $S_{rs,kl}=(H-R)_{rl,ks}$. The exact checker below verifies the second inequality by rational symmetric elimination on the connected components of the integer matrix. It finds forty zero one-dimensional blocks, six positive-definite blocks of size two, six positive-definite blocks of size three, and one block of size eleven with nine positive pivots and a zero block of dimension two. These account for all 81 dimensions.

For arbitrary complex $x,y$ the certificate yields
$$
16\mathcal F(A,B)=
 (x\otimes y)^*R(x\otimes y)+
 (x\otimes\overline y)^*S(x\otimes\overline y)\ge0 .
$$
This proves the assertion. Convex mixtures of these filter outputs satisfy the same flag inequality by linearity.

## Reproduction

From the repository root, run the following with Python 3.11 or later. The verifier constructs the matrix from the nine explicit intertwiners and the three literal swaps, verifies the negative minor, and checks the 81-dimensional certificate using integer and rational arithmetic. The tables and weights above suffice to reproduce it independently. [Standard-library verifier](../../checks/four-copy-werner/local-flag/check_equivariant.py)

```sh
python checks/four-copy-werner/local-flag/check_equivariant.py
```
