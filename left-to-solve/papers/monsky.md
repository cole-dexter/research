# The leading terms of the modular equations for Δ in characteristics 3, 5, 7 and 13

Cole Dexter (@cole-dexter) and GPT-6 via Codex are co-authors and owners of this note, its computations and its Lean proofs.

**Scope of verification.** The [Lean proof](../proofs/mo-153787-roots.lean) derives the characteristic 13 factorization from the signed seventh-power condition, inversion symmetry and even cardinality. Its arguments x and y are exchanged relative to the convention of the paper. The modular curve, quaternionic and theta series arguments are written mathematics.

[Paul Monsky](https://mathoverflow.net/questions/153787) conjectured the complete factorization of the leading homogeneous part of the modular equation relating $\Delta(q)$ and $\Delta(q^N)$ modulo $p$. His [follow-up](https://mathoverflow.net/a/162238) specifies three weight-two cusp forms for the multiplicities at $p=13$. We derive these formulas by evaluating the isogeny correspondence at the unique supersingular point. The multipliers on invariant differentials give the roots. Theta series of sublattices of the endomorphism ring count their multiplicities.

## Result

Let $\Delta(q)=q\prod_{n\ge1}(1-q^n)^{24}$, with $q=e^{2\pi i\tau}$ in the analytic expansions. Let $p=3,5,7$ or $13$, let $N\ne p$ be prime, let $\epsilon=(N/p)$ be the Legendre symbol and let $H_N\in\mathbb F_p[x,y]$ be the irreducible equation for $(\Delta(q),\Delta(q^N))$, normalized to be monic in $y$. It has total degree $N+1$. Write $H^*$ for its part of that degree, and $g_s=x^2+sxy+y^2$.

* At $p=3,5$ we have $H^*=(y-\epsilon x)^{N+1}$.
* At $p=7$ and $\epsilon=-1$ we have $H^*=(y^2+x^2)^{(N+1)/2}$. If $\epsilon=1$ and $N$ is odd, write $N=r^2+7s^2$ with $r\bmod7$ in $\{1,2,4\}$. Then $H^*=(y-x)^{2a}(y+x)^{2b}$, where $a+b=(N+1)/2$ and $a-b=r$. At $N=2$ it is $(y-x)^2(y+x)$.
* At $p=13$ and $N$ odd,
$$
H^*=g_{3\epsilon}^{a}g_{5\epsilon}^{b}g_{6\epsilon}^{c}g_{-2\epsilon}^{d},
\qquad a+b+c+d=(N+1)/2.
$$
With $A,B,C$ as in Monsky's follow-up, we have
$$
7(a,b,c)=(N+1)(1,1,1)-[q^N](A,B,C).
$$
At $N=2$ the answer is $(y+x)g_{-5}$.

The proof uses the classical modular polynomial and the total-degree observation in the question's first edit. The step that determines the multiplicities is to retain the action of each isogeny on differentials in (2). For context on the related Hecke recursions for powers of $\Delta$, see [A. Medvedovsky, §5](https://doi.org/10.2140/ant.2018.12.693).

## A common formula from the supersingular curve

Write $m=N+1$. In the four characteristics in order let $j_*=0,0,1728,5$, interpreted in $\mathbb F_p$. For an elliptic curve with a nonzero invariant differential write $D(E,\omega)$ for its discriminant modular form and $h(E,\omega)$ for the Hasse invariant, normalized to have expansion $1$ on the Tate curve. The following identity holds in characteristic $p$.

$$
h^{12/(p-1)}=(j-j_*)D.
$$

Indeed it follows by the $q$-expansion principle from $E_4^3=jD$, $E_6^2=(j-1728)D$ and $691 E_{12}=441E_4^3+250E_6^2$. At $p=3,5$ use $E_4\equiv1$, at $7$ use $E_6\equiv1$, and at $13$ use $E_{12}\equiv1$ as series. In the last case $250\cdot1728/691\equiv5\pmod{13}$. The Hasse invariant vanishes exactly on supersingular curves, so $j_*$ is the sole supersingular invariant and $x=1/(j-j_*)$ has series $\Delta(q)$.

For these modular facts we use [N. Katz, *p-adic properties of modular schemes and modular forms*](https://web.math.princeton.edu/~nmk/old/padicpropMFMS.pdf), §§1.4, 1.6, 1.9 and 2.0. In particular, take auxiliary full level $M=N^2$, prime to $p$, and fix the Weil pairing of the ordered basis to be a primitive $M$th root of unity. The resulting smooth modular curve over $\overline{\mathbb F}_p$ is connected, hence irreducible. It labels the $m$ subgroups $C$ of order $N$ and allows us to work at the points with extra automorphisms as well.

Let $\Phi_N$ denote the classical modular polynomial reduced modulo $p$. Then
$$
\Phi_N(j(E),Y)=\prod_{C}(Y-j(E/C)).
$$
Indeed the two sides are regular on the open full-level modular scheme over $\mathbb Z[1/M]$ after adjoining the primitive root of unity. They agree in characteristic zero by the cyclic-isogeny description of the modular polynomial, so smoothness gives the identity also in characteristic $p$. See [A. Sutherland, Lecture 20, §20.1](https://math.mit.edu/classes/18.783/2023/LectureNotes20.pdf) for the modular polynomial interpretation. In particular $\Phi_N(j_*,Y)=(Y-j_*)^m$, since supersingularity is preserved by isogeny. Consequently

$$
H_N(x,y)=(xy)^m\Phi_N(j_*+1/x,j_*+1/y)
$$

is a polynomial monic in each variable, by symmetry. The $m$ target invariants are generically distinct. At a Tate cusp their expansions are $j(q^N)$ and $j(\zeta_N^i q^{1/N})$ for $0\le i<N$, whose leading terms differ. Changes of full-level basis of determinant one fix $j$ and act transitively on the subgroups, since $\mathrm{SL}_2(\mathbb Z/N^2\mathbb Z)$ surjects onto $\mathrm{SL}_2(\mathbb F_N)$. The orbit therefore has size $m$, proving the generic minimal degree $m$ over $\overline{\mathbb F}_p(j)$. Fractional linear changes preserve this degree. Specializing at the Tate cusp with subgroup $\mu_N$ now gives the required irreducible equation (the nonconstant series $x$ is transcendental over the constant field).

For the quotient $\phi_C:E\to E/C$ choose $\omega_C$ by $\phi_C^*\omega_C=\omega$. Form the ratio

$$
G_C=\frac{D(E/C,\omega_C)}{D(E,\omega)}.
$$

It is independent of the scale of $\omega$. The Hasse invariant has the same value for both pairs. Indeed it is the scalar relating the $p$th iterate of the invariant derivation dual to $\omega$ to that derivation itself (Katz, §2.0). The two derivations are related by the étale isogeny $\phi_C$, hence so are their $p$th iterates. On the ordinary locus the target value of $1/(j-j_*)$ is therefore $xG_C$. We obtain

$$
x^{-m}H_N(x,xY)=\prod_C(Y-G_C). \tag{1}
$$

The right side is regular at the supersingular curve since both discriminants are units there. As $x$ has a pole there, no coefficient of the left side can have a positive power of $x$. This gives the degree bound of Monsky and Anna M. The term $y^m$ gives equality, and specialization gives $H^*(1,Y)$.

Fix the supersingular $E$ over $\overline{\mathbb F}_p$. Identify each $E/C$ with $E$. The resulting endomorphisms $\alpha$ have degree $N$ and run through the elements of reduced norm $N$ in $\mathcal O=\operatorname{End}(E)$ modulo left multiplication by $\mathcal O^\times$. Put $\alpha^*\omega=t(\alpha)\omega$. In the identification we have $\omega_C=t(\alpha)^{-1}\omega$. The weight of $D$ is twelve, so (1) becomes

$$
H^*(x,y)=\prod_{[\alpha]}\big(y-t(\alpha)^{12}x\big). \tag{2}
$$

The twelfth power is insensitive to the choice of identification because an automorphism preserves the nonzero discriminant.

We use [J. Voight, *Quaternion Algebras*](https://jvoight.github.io/quat-book.pdf), Theorems 13.3.11 and 42.1.9, Corollary 42.3.7 and §§42.4.3–8. By Deuring's theorem $\mathcal O$ is a maximal order in the rational quaternion algebra ramified at $p$ and infinity. The map $t$ on endomorphisms is a unital ring map into a field of characteristic $p$. At $p$ the maximal order has unique two-sided maximal ideal $\mathfrak P$ with residue field $\mathbb F_{p^2}$, and reduced norm induces the finite field norm. Thus $t$ is reduction followed by one of the two embeddings of this field and

$$
t(\alpha)^{p+1}=N\pmod p.
$$

Quaternion conjugation induces Frobenius on the residue field and permutes the elements of norm $N$. Hence the multiset of $c=t(\alpha)^{12}$ in (2) is invariant under inversion, since $N^{12}=1$ modulo $p$. Here we count elements first, then divide multiplicities by the constant $|\mathcal O^\times|$. By Euler's criterion $c=\epsilon$ for $p=3,5$, $c^2=\epsilon$ for $p=7$, and $c^7=\epsilon$ for $p=13$. This proves the first case and the nonsplit case at $7$.

## A theta series for each multiplicity

For the rest take $p=7$ or $13$. Write $Q$ for the reduced norm on $\mathcal O$, and $w=|\mathcal O^\times|$, equal to $4$ and $2$ respectively by the automorphisms of elliptic curves. For each line $L$ in $\mathbb F_{p^2}$ over $\mathbb F_p$, set
$$
\Lambda_L=t^{-1}(L),\qquad
\Theta_L=\sum_{\alpha\in\Lambda_L}q^{Q(\alpha)}.
$$
Partition the $p+1$ lines into two classes by the square class of the norm of any nonzero element of the line.

**Claim.** For any weights $b(L)$ summing to zero separately in each class,
$$
T_b=\frac1w\sum_L b(L)\Theta_L\quad\text{belongs to } S_2(\Gamma_0(p^2)).
$$
Its coefficient at any $n$ prime to $p$ is $w^{-1}\sum_{Q(\alpha)=n} b(\mathbb F_p t(\alpha))$.

To prove the claim, use the polar pairing $\operatorname{Trd}(u\bar v)$ of $Q$. The determinant of $\mathcal O$ is $p^2$, and $[\mathcal O:\Lambda_L]=p$, so $\Lambda_L$ has determinant $p^4$. Its dual lies in $p^{-1}\mathcal O$. Indeed $\Lambda_L$ contains the inverse image of $0$ under $t$, an index-$p^2$ ideal $P$. The trace pairing of $P$ with $\mathcal O$ is divisible by $p$, so $p^{-1}\mathcal O\subset P^\#$, with equality by comparing covolumes. Thus $p^2Q$ is integral on $\Lambda_L^\#$ and its level divides $p^2$. By the theta transformation theorem ([J. Hanke, Corollary 2.3.2](https://arxiv.org/abs/1105.5759)) these are weight-two forms on $\Gamma_0(p^2)$ with trivial character since the determinant is square.

Lines in the same class give lattices in the same genus. Away from $p$ their localizations coincide. At $p$, choose nonzero representatives with identical residue norm by scaling one by $\mathbb F_p^\times$. Their quotient has norm one and lifts to a unit of reduced norm one in $\mathcal O_p$. In fact lift it arbitrarily, then divide by the unique square root congruent to $1$ of the lifted norm in $1+p\mathbb Z_p$. Left multiplication by this unit is the required isometry. The difference of theta series of two lattices in the same genus is cuspidal. To see this directly, at $a/c$ with $c>0$ split the rank-four sum into residue classes modulo $c$. As $y\downarrow0$, Gaussian summation on each class gives
$$
\lim_{y\downarrow0} y^2\Theta_L(a/c+iy)=
\frac{1}{c^4\sqrt{\det \Lambda_L}}
\sum_{v\in\Lambda_L/c\Lambda_L} e^{2\pi i a Q(v)/c}.
$$
Indeed each scaled Gaussian sum is a Riemann sum for the Gaussian of the Gram matrix. The right side agrees for locally isometric lattices by the Chinese remainder theorem. This limit is a nonzero fixed multiple of the cusp constant term, by the weight-two slash action. At infinity the constant term is $1$ for every lattice. This proves cuspidality, and the coefficient formula follows because an element of norm prime to $p$ reduces to a point on exactly one line.

## Characteristic seven

For $L=\mathbb F_7 z$ the value $c=z^{12}$ runs through the fourth roots of unity twice as $L$ runs through the eight lines, since $\mathbb F_{49}^\times$ is cyclic of order $48$. The two norm classes are distinguished by $c^2$. Use weights $1$ for $c=1$, $-1$ for $c=-1$, and zero otherwise. The claim gives a cusp form of weight two and level $49$ with first coefficient $1$, since all units give $c=1$.

This space has dimension one by the [genus formula, Stein, Proposition 6.1](https://wstein.org/books/modform/modform/dimension_formulas.html) (index $56$, eight cusps, no elliptic points of order two and two of order three). To compute its normalized form use $K=\mathbb Q(\sqrt{-7})$, of class number one. On integral ideals prime to $\mathfrak p=(\sqrt{-7})$ take
$$
\psi((u))=\left(\frac{u\bmod\mathfrak p}{7}\right)u.
$$
The two choices of generator differ by $-1$, a nonsquare modulo $7$. This is a Hecke character of infinity type one and conductor $\mathfrak p$. By the Hecke–Shimura theorem ([M. Schütt, Theorem 1.4](https://arxiv.org/abs/math/0511228)), $\sum_{(I,\mathfrak p)=1}\psi(I)q^{\mathrm N I}$ is a normalized weight-two cusp form of level $7\cdot7$ with trivial character, since the quadratic character of $K$ cancels the finite character on integers. It therefore equals $T_b$.

If $\epsilon=1$, quadratic reciprocity gives splitting in $K$. For odd $N$, writing an element of norm $N$ as $(u+v\sqrt{-7})/2$ forces $u,v$ even since two odd squares would give norm even. This proves the asserted representation with $r$ a square modulo $7$ after a possible sign change. The two ideals contribute $2r$. Thus the multiplicities of $1,-1$ differ by $2r$ and sum to $N+1$. They are even because $(N+1)/2\equiv r\pmod 2$, by the representation modulo $4$. At $2$ the generators $(1\pm\sqrt{-7})/2$ both reduce to $4$, giving difference $1$.

## Characteristic thirteen

For a line $L=\mathbb F_{13} z$ let $c=z^{12}$ and $u=c^8$. The fourteen lines map bijectively to $\mu_{14}$ under $c$, with norm class given by $c^7$. On each class $u$ runs through $\mu_7$ exactly once. At norm $N$ we have $u=\epsilon c$. The value $-(u+u^{-1})$ equals $-2$ for $u=1$ and takes values $3,5,6$ on the three remaining inverse pairs, as follows from
$$
\frac{X^7-1}{X-1}=\prod_{s\in\{3,5,6\}}(X^2+sX+1)\quad\text{in }\mathbb F_{13}[X].
$$

For $s=3,5,6$ use the weight
$$
b_s(L)=1-\frac72\mathbf1_{\{-(u+u^{-1})=s\}} .
$$
Its sum is zero on each class. Put $(A,B,C)=(T_{b_3},T_{b_5},T_{b_6})$. If the number of roots in a given pair, counted with multiplicity in (2), is $2a_s$, inversion invariance gives the factor $g_{\epsilon s}^{a_s}$. The coefficient of $T_{b_s}$ at $N$ is $N+1-7a_s$. For odd $N$ the remaining root $c=\epsilon$ has even multiplicity, as required.

### Identification of the three forms

Here are details of the finite computations identifying these cusp forms. Work in the algebra $i^2=-13$, $j^2=-7$, $ij=-ji$. This algebra is ramified at $13$ because $-7$ is a nonsquare there, split at $7$ because $-13$ is a square there, and ramified at infinity, hence split also at $2$ by reciprocity. A maximal order has basis
$$
1,\quad e=(1+j)/2,\quad f=(i+ij)/2,\quad g=(j+ij)/7.
$$
Indeed $e^2=e-2$, $f^2=-26$, $g^2=-2$, and
$$
ef=-2+4e+4f-14g,\qquad eg=-1+e+f-3g,\qquad fg=-5-3e-f+4g.
$$
Reversing the factors follows by quaternion conjugation, which preserves the lattice. The determinant of the trace pairing in this basis is $13^2$, proving maximality. By the Deuring correspondence and uniqueness of the supersingular invariant we may use this order.

For $\alpha=a+be+cf+dg$ we have
$$
Q=a^2+ab+2b^2+26c^2+2d^2+bd+13cd,
\quad t(\alpha)=a+7b+(7b+2d)J,
\qquad J^2=6\text{ in }\mathbb F_{169}.
$$
Indeed $i$ maps to zero and $j$ to $J$. Either choice of $J$ gives the same inverse pairs. Write $M_s(n)$ for half the count of tuples at norm $n$ with $-(u+u^{-1})=s$, using $u=t(\alpha)^{96}$. The factor one half accounts for the units. The enumeration gives

| $n$ | $M_3$ | $M_5$ | $M_6$ | $M_{-2}$ | $A_n$ | $B_n$ | $C_n$ |
|---:|---:|---:|---:|---:|---:|---:|---:|
|1|0|0|0|1|1|1|1|
|2|0|2|0|1|3|−4|3|
|3|0|2|2|0|4|−3|−3|
|4|2|4|0|1|0|−7|7|
|5|0|2|2|2|6|−1|−1|
|6|4|2|4|2|−2|5|−2|
|7|2|0|4|2|1|8|1|
|8|6|4|2|3|−6|1|8|
|9|6|2|4|1|−8|6|−1|

For reproducibility it suffices to loop over $|a|,|b|,|c|,|d|\le10$, retain $1\le Q\le9$, and add $1/2$ to column $-2\operatorname{Re}(t^{96})\bmod13$, where $\operatorname{Re}(x+yJ)=x$. The bound follows from
$$
Q=(a+b/2)^2+13(c/2)^2+7(b/2+d/7)^2+91(c/2+d/7)^2 .
$$
For each $s=3,5,6$ the corresponding Fourier coefficient is the sum of the four counts less $7M_s/2$. This proves the formula at $N=2$ and recovers precisely the nine initial coefficients in the question's follow-up.

### Why nine coefficients suffice

The genus of $X_0(169)$ is eight by the genus formula (index $182$, fourteen cusps, and two elliptic points each of orders two and three). Here is an independent rank check that the first nine coefficient functionals span the dual. It uses Manin's presentation of modular symbols and the prime-to-level Hecke action, as in [W. Stein, *Modular Forms, a Computational Approach*, Chapter 3](https://wstein.org/books/modform/modform/weight_two.html), especially Theorem 3.13 and Lemma 3.22.

Take the closed symbol $v=\{1/3,1\}$, whose endpoints both represent the cusp $0$. The eight symbols $T_nv$ for $n=1,2,3,4,5,6,8,9$ are independent over $\mathbb Q$. The calculation below gives the ranks modulo $1009$ of the relation rows alone and with the successive symbols adjoined
$$
153,154,155,156,157,158,159,160,161 .
$$
The initial rational rank is $182-(2\cdot8+14-1)=153$ by relative homology, so these lower bounds suffice. In the pseudocode a bracket $[c:d]$ denotes a unit vector indexed by the projective class modulo $169$. Use representatives $(1,j)$ for $0\le j<169$ and $(13j,1)$ for $0\le j<13$. All continued fractions are taken over the rationals.

~~~
For each representative (c,d) insert the two rows
  [c:d] + [d:-c]
  [c:d] + [d:-c-d] + [-c-d:c]
Path(x):
  (A,B,C,D) = (0,1,1,0)
  S = zero row
  repeat:
    h = floor(x)
    (A,B,C,D) = (B,A+h*B,D,C+h*D)
    S += [(B*C-A*D)*D:C]
    if x == h return S
    x = 1/(x-h)
For n in (1,2,3,4,5,6,8,9):
  insert the sum over a*d=n, a,d positive, and 0 <= b < d of
    Path((a+b)/d) - Path((a/3+b)/d)
~~~

Here Path computes $\{\infty,x\}$ by joining successive convergents with determinant-one matrices. Ranks are obtained by ordinary row elimination. Finally, a dependence of the eight coefficient functionals over $\mathbb C$ would give a dependence of the corresponding Hecke operators on cusp forms. Indeed if $T$ is the same linear combination of operators then $a_1(Tg)=0$ for every cusp form $g$, and commutativity gives $a_n(Tf)=a_1(T T_n f)$ for every $n$, so all Fourier coefficients of $Tf$ vanish. The operators preserve the real structure given by conjugating Fourier coefficients, so there would also be a real dependence. This real relation kills antiholomorphic as well as holomorphic differentials, and hence absolute homology by duality. It contradicts the rank calculation on $v$. The nine coefficients thus determine each form uniquely.

## Reproducing the arithmetic

The three [verification scripts](../computations/monsky/) use only the Python 3.8+ standard library. From the repository root run

~~~sh
python3 computations/monsky/check.py
python3 computations/monsky/manin.py
python3 computations/monsky/verify.py
~~~

The first two check the order, the nine rows of the table and the modular-symbol ranks. The last is an optional numerical check. It tests the total counts and their parities at all 167 primes below $1000$ other than $13$. At $N=499$ it recovers $(66,72,81,31)$, the exponents reported by Monsky using Andrew Sutherland's data.
