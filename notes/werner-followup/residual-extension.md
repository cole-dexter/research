# A Bose extension with a strictly PPT marginal for the four-qutrit charge test

Cole Dexter and GPT 6.2 Astra

Let $d=27$ and $G=\mathbb F_3^3$. For $u,v\in G$ write $D_{u,v}|j\rangle=\omega^{v\cdot j}|j+u\rangle$, $\omega=e^{2\pi i/3}$. Let $H_0,H_1,H_2$ be the residual Bell-diagonal matrices for the collective shift charges $(0,0),(1,0),(2,0)$ in the four-qutrit Weyl decomposition. The physical test for a rank-two first factor $(I+X-2X^2)/\sqrt{18}$ and a residual dyad is the expectation of $H=(H_0+H_1+4H_2)/6$ on a product vector in $\mathbb C^{27}\otimes\mathbb C^{27}$. [Collective Weyl coordinates](weyl-dual.md) · [Earlier PPT and CCNR tests](charge-pairs.md)

A separable residual state on $AB$ admits an extension to $ABB'$ supported in $\operatorname{Sym}^2(BB')$ by giving both copies the same pure Bob state in each product term. For the residual observable $H$, the minimum over states admitted by this first Bose extension is at most $-9/52$. Even requiring the same $AB$ marginal to be PPT and to satisfy CCNR admits an exact negative value below $-1/10000$. The exact minimum on physical residual product vectors is **zero**, by the filtered Choi certificate for these weights. The subsequent charge-polygon theorem establishes nonnegativity for every rank-two logical factor and every residual dyad. The negative marginal below therefore gives a specific separation between the first Bose extension, even with these two extra marginal tests, and the physical product-state minimum. [Filtered Choi proof and equality example](filtered-choi.md) · [Charge-polygon theorem](collective-product.md)

## Fourier formula for the extension

Write $|D_z\rangle=d^{-1/2}\operatorname{vec}D_z$ for the normalized residual Bell vector, $z=(u,v)$. For a unit vector $y$ on $G^2$ put

$$
|\psi_\ell\rangle=\sum_z y_z |D_z\rangle_{AB}\otimes\bar D_z|\ell\rangle_{B'},\qquad
\Sigma_y=d^{-1}\sum_{\ell\in G}|\psi_\ell\rangle\langle\psi_\ell|.
$$

The $AB$ marginal is Bell diagonal with probabilities $p_z=|y_z|^2$, since the $D_z$ are Hilbert–Schmidt orthogonal. In the displayed basis for the extension, swapping $B,B'$ acts as the identity on $\ell$ and as a symplectic Fourier involution $F$ on $z$ with entries

$$
 F_{w,z}=d^{-1}\omega^{[w,z]},\qquad [(a,b),(u,v)]=a\cdot v-b\cdot u.
$$

The entries follow by contracting the two normalized Bell vectors and using the Weyl commutator (reversing the pairing convention conjugates $F$). In these conventions the scalar is $d^{-1}D_w^{\mathsf T}D_z^{\mathsf T}\bar D_w\bar D_z$, equal to the stated phase times the identity. Thus $y=(I+F)g/\|(I+F)g\|$ yields a Bose extension for any seed $g$ whose numerator is nonzero.

Take $g$ equal to one on the twelve labels with zero clock and with physical shifts a permutation of $(1,-1,0,0)$, and zero elsewhere. Exact summation gives the three residual expectations

$$
(\langle H_0\rangle,\langle H_1\rangle,\langle H_2\rangle)
 = (27,-27,-27)/104 .
$$

For the specified mixture the value is $-9/52$. More generally this same extension is negative for *every* probability mixture on this line that assigns less than half its mass to the neutral charge.

## A common marginal with a Bose extension, positive partial transpose and CCNR

The [certificate](../../checks/four-copy-werner/residual-extension/bose_ppt_marginal.json) describes seven integer seeds in the coordinate basis $1,i\sqrt3$, their positive mixture weights, and one maximally mixed component. Symmetrize each seed as above. Average over physical site permutations and the common one-qutrit linear label maps that fix $(1,0)$. These are the orbit operations used in the fixed-charge reduction, and they preserve existence of a Bose extension. The residual maximally mixed component extends using $I_A/d$ times the normalized projector onto $\operatorname{Sym}^2(BB')$.

The [verifier](../../checks/four-copy-werner/residual-extension/bose_extension.py) computes the resulting normalized Bell probabilities exactly. It checks three properties.

* The expectation of $H$ is approximately $-0.000164911111$, and is strictly less than $-1/10000$ by rational arithmetic.
* The $AB$ partial transpose is strictly positive. Its 27 identical position-sum blocks are real by clock reflection. Fraction-free elimination verifies that all 27 leading principal minors of one block are positive.
* The sum of the moduli of the symplectic Fourier transform of $p$ is less than $12$, against the necessary CCNR bound $27$ for separability. Integer square roots enclose the sum.

These are properties of the **same residual state**. Positivity on the two inequivalent three-party partial transposes is a further constraint in the stronger extension test below.

## Exact matrices for imposing PPT on the extension itself

For a stronger test require one common extension to be positive under partial transposition across both $A$ and $B$ (equivalently $B'$ by swap). The following reindexing specifies this remaining semidefinite program without constructing the full $19683$-dimensional three-party matrix.

Twirling by $D_g\otimes\bar D_g\otimes\bar D_g$ preserves all the tests. Every twirled extension has physical entries

$$
\Sigma_{ijk,i'j'k'}=d^{-1}\mathbf1_{i-j-k=i'-j'-k'}
 Q_{i-j,i-k\,;\,i'-j',i'-k'}
$$

for one $d^2$-dimensional matrix $Q$. To see this, invariance under clock forces equality of the signed positions. Simultaneous shifts move this common index through all $d$ values while preserving both differences. This gives a unitary equivalence to $I_d/d\otimes Q$. Swapping $j,k$ swaps the two indices of $Q$, so $Q$ need only act on $\operatorname{Sym}^2(\mathbb C^{27})$, of dimension $378$. Impose $Q\succeq0$, $\operatorname{Tr}Q=1$.

* **Transpose on $B$.** The sum $i+j-k$ is conserved. In each of its $d$ translated blocks use $a=i-k,\ b=j-k$. The matrix is $K_B/d$, where
  $$(K_B)_{a,b\,;\,a',b'}=Q_{a'-b,a\,;\,a-b',a'}.$$
  Impose positivity of this single $729$-dimensional block.
* **Transpose on $A$.** The sum $s=i+j+k$ is conserved. Because $3=0$ in $G$, simultaneous shifts also preserve $s$. Parametrize $(i,j,k)=(r,r+x,s+r-x)$ and Fourier transform in $r$. Apart from a positive factor the blocks are
  $$(K_A^{s,\xi})_{x,x'}=\sum_{w\in G}\omega^{\xi\cdot w}Q_{w-x,w+x-s\,;\,-w-x',-w+x'-s}.$$
  There are $729$ choices of $s,\xi$. Bose support identifies $x$ with $s-x$, so it suffices to test the even subspace of dimension $14$ in each block.
* **Objective.** The reduced state is Bell diagonal and has probabilities
  $$p_{u,v}=d^{-1}\sum_{b,b'\in G}Q_{u,b\,;\,u,b'}\omega^{v\cdot(b'-b)}.$$
  The objective is $\sum_{u,v}p_{u,v}h(u,v)$ for the selected weighted charge observable. All constraints are independent of the charge weights.

The [index checker](../../checks/four-copy-werner/residual-extension/extension_reindex.py) compares the formulas to direct physical entry permutations for each scalar index and Fourier phase over $\mathbb F_3$. The coordinate derivation applies componentwise to $G$. This formulation identifies a route to testing the stronger hierarchy. The bounds above do not determine its sign.

## Reproduction

From the repository root, run the first checker with NumPy installed and the second with the Python standard library. Both replays use exact arithmetic.

```sh
python3 checks/four-copy-werner/residual-extension/bose_extension.py
python3 checks/four-copy-werner/residual-extension/extension_reindex.py
```
