# Four-copy positivity on pairs of planes that correct one erasure

Cole Dexter and GPT 6.2 Astra · Supporting note to the [four-copy Werner investigation](../four-copy-werner.md)

Let $U,V:\mathbb C^2\to (\mathbb C^3)^{\otimes4}$ be isometries. Suppose every unit vector in the range of $U$ has the same one-site density matrix $\tau_i$ at each site $i$, and likewise let $\sigma_i$ describe the range of $V$. Equivalently, each plane corrects the erasure of any one physical site. This is the Knill–Laflamme condition for this erasure channel: polarization gives $\operatorname{Tr}_{\bar i}(U XU^*)=\tau_i\operatorname{Tr}X$ for every logical two-by-two matrix $X$. [Knill and Laflamme, Phys. Rev. A 55, 900–911 (1997)](https://doi.org/10.1103/PhysRevA.55.900)

Write $H=I-|\Omega_3\rangle\langle\Omega_3|/2$, with $\Omega_3=\sum_a |aa\rangle$. The following bound holds on the entire four-dimensional logical space, so it covers arbitrary complex $C=UMV^*$ and every ratio of its singular values:
$$
 (U\otimes\bar V)^*H^{\otimes4}(U\otimes\bar V)
 \succeq\left(1-\frac12\sum_{i=1}^4\operatorname{Tr}(\tau_i\sigma_i)\right)I \succeq 0.
$$
The one-site marginals may be biased. An earlier one-sided test gives margin $1/3$ against arbitrary opposite planes if every codeword has four maximally mixed one-site marginals. Here the erasure condition is imposed on both planes. [One-sided marginal bound](marginals-and-planes.md)

**Proof.** Let $x,y$ be the two orthonormal columns of $U$. On two whole-word replicas consider their normalized wedge $w=(x\otimes y-y\otimes x)/\sqrt2$, and let $F_i$ swap the two copies at site $i$. The swap identity gives
$$
 \langle w,F_iw\rangle=\operatorname{Tr}(x_i y_i)
  -\|\operatorname{Tr}_{\bar i}|x\rangle\langle y|\|_F^2
  =\operatorname{Tr}\tau_i^2 ,
$$
where $x_i,y_i$ denote the pure-state marginals. The global swap is $-1$ on $w$. Hence the number of sites with an antisymmetric outcome in the simultaneous local swap test is either one or three. If $p_U$ is the probability of three, then $\sum_i\operatorname{Tr}\tau_i^2=2-4p_U$. Define $p_V$ similarly.

Put $E_i=|\Omega_3\rangle\langle\Omega_3|$ at site $i$ with identities elsewhere. The commuting Bell projectors $E_i/3$ give $H^{\otimes4}\succeq I-(1/2)\sum_i E_i$: on the sector with $k$ Bell hits this reads $(-1/2)^k\ge1-3k/2$. The compression of $E_i$ by $U\otimes\bar V$ is $\operatorname{Tr}(\tau_i\sigma_i)I$. This follows from the two constant-output channels and $\langle\Omega|X\otimes\bar Y|\Omega\rangle=\operatorname{Tr}(XY)$ for Hermitian $X,Y$. The resulting margin is exactly
$$
1-\tfrac12\sum_i\operatorname{Tr}(\tau_i\sigma_i)
 =p_U+p_V+\tfrac14\sum_i\|\tau_i-\sigma_i\|_F^2 ,
$$
which proves the claim.

## A test with nonconstant marginals

For an arbitrary plane $U$, let $\sigma_0=I$ and let $\sigma_1,\sigma_2,\sigma_3$ be the Pauli matrices. Put $T_{ir}=\operatorname{Tr}_{\bar i}(U\sigma_rU^*)/2$, write $\tau_i=T_{i0}$, and set
$$
a_U^2=\sum_{i,r\ge1}\|T_{ir}\|_F^2,\qquad
 b_{Ur}=\sum_i\operatorname{Tr}(\tau_iT_{ir})\quad(1\le r\le3).
$$
The same wedge calculation gives $\langle w,F_iw\rangle=\|\tau_i\|_F^2-\sum_{r=1}^3\|T_{ir}\|_F^2$, since $x_i=\tau_i+T_{i3}$, $y_i=\tau_i-T_{i3}$ and the transition marginal is $T_{i1}+iT_{i2}$. Consequently the computable, basis-independent quantity
$$
 L(U)=\sum_i\|\tau_i\|_F^2+a_U^2+2\|b_U\|_2
      =2-4p_U+2a_U^2+2\|b_U\|_2
$$
gives
$$
 (U\otimes\bar V)^*H^{\otimes4}(U\otimes\bar V)
 \succeq [1-\tfrac12\sqrt{L(U)L(V)}] I .
$$
Thus strict product $L(U)L(V)<4$ gives a positive margin also under small changes of both planes.

To verify the estimate, put a pure logical vector in Schmidt form $s_0|00\rangle+s_1|11\rangle$ by choosing the two logical bases. Use the Pauli basis on Alice and its complex conjugate on Bob. Write $z=s_0^2-s_1^2$, $c=2s_0s_1$, with $s_0^2+s_1^2=1$. The coefficient matrix $M_{rs}=\langle\sigma_r\otimes\bar\sigma_s\rangle$ has the block $\left(\begin{smallmatrix}1&z\\z&1\end{smallmatrix}\right)$ on $I,Z$ and $cI$ on $X,Y$, with other entries zero. This real matrix is positive semidefinite. Expanding the logical density matrix in the Pauli basis shows its expectation of $\sum_iE_i$ is $\sum_{irs}M_{rs}\operatorname{Tr}(T^U_{ir}T^V_{is})$. Cauchy–Schwarz for this positive semidefinite form bounds it by the geometric mean of the two self-terms. For $U$ the self-term is at most $L(U)$, since $0\le c\le1$ and $2z b_{U3}\le2\|b_U\|_2$. The sums of squared norms and the length of $b_U$ are invariant under logical basis changes. The Bell-sector inequality finishes the proof.

## An exact biased example

In a list of words the weight $m$ denotes a real ket coefficient $\sqrt{m/7}$. Take the two columns of $U$ as follows.

| Column | Words in the computational basis | Corresponding weights |
|---|---|---|
| $x$ | 0010, 0121, 0202, 1000, 2101 | 2, 1, 1, 2, 1 |
| $y$ | 0001, 0100, 1012, 1210, 2020 | 2, 2, 1, 1, 1 |

Every word has coordinate sum $1\pmod 3$, and the two lists are disjoint. Distinct words therefore differ at two or more sites. All four one-site marginals on both columns are $\operatorname{diag}(4,2,1)/7$, and all four transition marginals vanish. The one-sided single-hit norm estimate here uses $\sum_i\lambda_{\max}(\tau_i)=16/7>2$. The two-sided bound gives a margin of at least $1/7$ for this plane paired with any local-unitary image of itself, since its sum of purities is $12/7$.

For a concrete different partner, add one modulo three to the first symbol in every word to obtain $V$. The one-site overlap bound improves to $3/14$. An independent check directly uses the partial traces of all four matrices $|u_r\rangle\langle v_s|$ on all 16 subsets. In the ordered product basis $00,01,10,11$, the exact matrix of $784H^{\otimes4}$ after compression is
$$
\begin{pmatrix}
348&4\sqrt2&-2\sqrt2&38\\
4\sqrt2&312&8\sqrt2&0\\
-2\sqrt2&8\sqrt2&316&0\\
38&0&0&338
\end{pmatrix}.
$$
Gershgorin and $\sqrt2<3/2$ give the stronger example-specific lower bound $3/8$ on the normalized compression. The checker works over $\mathbb Z[\sqrt2]$ and uses only Python's standard library. The unrestricted four-copy endpoint remains open. [Exact physical check](../../checks/four-copy-werner/local-flag/check_erasure_planes.py)
