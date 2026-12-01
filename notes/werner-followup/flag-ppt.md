# The PPT minimum of the signed flag with one residual Werner factor

Cole Dexter and GPT 6.2 Astra · [Four-copy Werner investigation](../four-copy-werner.md)

The minimum of the one-residual signed flag over normalized states with positive partial transpose (PPT) is exactly $-1/14$. A rational optimizer extends with the same expectation to three residual factors. Consequently the decomposable certificate for equivariant filters cannot extend to the full filter coefficient spaces. The physical filter question tests product vectors in those spaces and remains open. [Equivariant certificate](flag-equivariant.md)

## The operator and its bipartition

Write $F|ij\rangle=|ji\rangle$ for the swap of two qutrits, $p=|0\rangle\langle0|$, $Q=I-p$ and $V=p\otimes p+Q\otimes Q$. The signed flag couples the residual operator $W=I-F/2$ to the helper operator $V-F/2$. With unnormalized $\Omega=\sum_{i=0}^2|ii\rangle$ the helper is the Bob partial transpose of $T=V-|\Omega\rangle\langle\Omega|/2$. For $m$ residual pairs set
$$
K_m=W^{\otimes m}\otimes(V-F/2).
$$
Alice holds her $m$ residual qutrits and her helper qutrit. Bob holds the other $m+1$ qutrits; $\Gamma$ below transposes all of Bob's factors in the displayed basis. This is a $9$-by-$9$ bipartition at $m=1$ and an $81$-by-$81$ bipartition at $m=3$.

A physical filter $A$ contributes the single coefficient vector $\sum_i A|i\rangle\otimes|i\rangle$ on Alice's side, and $B$ gives its counterpart on Bob's side. Their product expectation against $K_m$ equals the signed flag on the two filters, since both helper matrices $V,F$ are real and symmetric. A decomposition $K_m=P+R^\Gamma$ with $P,R\succeq0$ would give nonnegative pairing against every PPT state by $\operatorname{Tr}(R^\Gamma\rho)=\operatorname{Tr}(R\rho^\Gamma)$. The optimizer below is a mixed state on the joint coefficient spaces. Earlier PPT activation of the endpoint Werner state concerns a physical PPT helper and a joint distillation test. Shor, Smolin and Terhal exhibited such a helper in 2001. [Shor, Smolin and Terhal, *Phys. Rev. Lett.* **86**, 2681–2684](https://doi.org/10.1103/PhysRevLett.86.2681) · [Comparison with the single-filter constraint](flag-activation.md)

## A rational optimizer

On the residual pair let $P_\pm=(I\pm F)/2$; their dimensions are $6,3$. Use the following five orthogonal projectors on the helper pair, in order:
$$
p\otimes p,\qquad (Q\otimes Q)P_+,\quad (Q\otimes Q)P_-,\quad
(p\otimes Q+Q\otimes p)P_+,\quad (p\otimes Q+Q\otimes p)P_- .
$$
Here $P_\pm$ in helper expressions acts on that pair. For $d=(x,y,z,u,v)$, let $D(d)$ be the linear combination of these projectors with coefficients $d$. Their dimensions and their traces against $V-F/2$ are
$$
g=(1,3,1,2,2),\qquad b=(1/2,3/2,3/2,-1,1).
$$
Write $R=P_+\otimes D(d)+P_-\otimes D(d')$. Its trace and pairing with $K_1$ are
$$
N=6g\cdot d+3g\cdot d',\qquad E=3b\cdot d+(9/2)b\cdot d'.
$$
Choose
$$
d=(6,2,0,1,3),\qquad d'=(0,0,0,8,0).
$$
Then $R\succeq0$, $N=168$, and $E=-12$.

For the PPT check, on the residual vector $\Omega$ the partial transpose of $R$ is $D(2d-d')^\Gamma$; on its orthogonal complement it is $D(d+d')^\Gamma/2$. On the helper subspace spanned by $|00\rangle,(|11\rangle+|22\rangle)/\sqrt2$, the matrix of $D(d)^\Gamma$ is
$$
\begin{pmatrix}
x & (u-v)/\sqrt2\\
(u-v)/\sqrt2 & (3y-z)/2
\end{pmatrix}.
$$
The remaining eigenvalues are $(y+z)/2$ on the three-dimensional orthogonal complement in $Q\otimes Q$, and $(u+v)/2$ on the four-dimensional mixed sector. For $d+d'=(6,2,0,9,3)$ and $2d-d'=(12,4,0,-6,6)$ the two-by-two blocks have nonnegative diagonal entries and zero determinant. The remaining eigenvalues are nonnegative. Thus $\rho=R/168$ is PPT with $\operatorname{Tr}(K_1\rho)=-1/14$.

## Optimality on the full PPT cone

Averaging over a common $U(3)$ on the two residual qutrits gives the two blocks $P_\pm$ by the symmetric and antisymmetric decomposition. On the helper, average over a common block-diagonal $U(1)\times U(2)$. The line-line, symmetric qubit-qubit and antisymmetric qubit-qubit sectors are inequivalent irreducible representations, distinguished by their $U(1)$ charge or by the $U(2)$ representation. The mixed sector consists of two equivalent copies on $p\otimes Q$ and $Q\otimes p$. Averaging under simultaneous exchange of Alice and Bob diagonalizes this remaining two-by-two multiplicity matrix in the symmetric and antisymmetric basis. The local twirls preserve positivity and PPT; the exchange preserves PPT because partial transpose on Alice is the full transpose of partial transpose on Bob. All three averages preserve $K_1$ and trace. Every possible objective value is therefore attained in the displayed form, with $d,d'\ge0$ coordinatewise.

Write $\ell(d)=x+3y-z$, $j(d)=u-v$, $m(d)=u+v$. PPT gives the three inequalities
$$
L_1=\ell(d+d')-2j(d+d')\ge0,\quad
L_2=\ell(2d-d')+2j(2d-d')\ge0,\quad
L_3=m(2d-d')\ge0.
$$
The first two test the above two-by-two block on $(1,-\sqrt2)$ and $(1,\sqrt2)$, respectively. The third tests the mixed sector. The exact linear identity
$$
14E+N=24L_1+\tfrac32 L_2+6L_3+96z
       +12x'+36y'+120z'+24v'
$$
proves $E/N\ge-1/14$. The state above attains equality.

## Three residual factors and reproduction

Tensor $\rho$ with the normalized product projector $|0\rangle\langle0|_A\otimes|1\rangle\langle1|_B$ on each of two additional residual pairs. Both projectors are PPT and have expectation one against $W$, since $\langle01|F|01\rangle=0$. Regrouping the factors locally gives a normalized PPT state with expectation $-1/14$ against $K_3$. This excludes every decomposable certificate on the unrestricted coefficient spaces. The exact minimum computed above concerns $K_1$.

The standard-library verifier constructs both $81$-dimensional matrices $R,R^\Gamma$ in the physical basis and checks positivity by rational symmetric elimination, obtaining ranks $54,68$. It verifies the objective with literal swaps and the lower-bound identity on all ten symmetry sectors. Run `python3 checks/four-copy-werner/local-flag/check_flag_ppt.py` from the repository root. [Exact verifier](../../checks/four-copy-werner/local-flag/check_flag_ppt.py)
