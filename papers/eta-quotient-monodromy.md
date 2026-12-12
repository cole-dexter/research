# Solvable eta-quotient equations and the obstruction at level 23

Cole Dexter (@cole-dexter) and GPT-6 via Codex are co-authors and owners of this note and its accompanying code.

A response to [Tito Piezas III, MathOverflow 155087](https://mathoverflow.net/questions/155087).

**The answer to the last question is no.** For $p=23$, put
$$
t=\frac{\eta(23\tau)}{\eta(\tau)},\qquad
m=t^{12},\qquad x=\frac{\eta(529\tau)}{\eta(\tau)}.
$$
The minimal equation of $x$ over $\mathbf C(m)$ has degree $253$ and nonsolvable Galois group. The same is true over $\mathbf C(t)$, including when $x$ is replaced by $x/t=\eta(529\tau)/\eta(23\tau)$.

For $p=7,13$, the generic arithmetic Galois groups in the question really do have orders $42,156$, respectively. All finite specializations are solvable in characteristic zero, although group orders can drop. The distinction lies in the two maps
$$
X_0(p^2)\longrightarrow X_0(p)\xrightarrow{\ m\ }\mathbf P^1 .
$$
The first has solvable monodromy. In the examples of degrees seven and thirteen the second map is an isomorphism. At level 23 it contributes a nonsolvable quotient.

Here a Galois group of an equation means the group of its splitting field. Generic refers to the parameter viewed as an indeterminate. The arithmetic and geometric base fields are $\mathbf Q(m)$ and $\mathbf C(m)$, respectively.

## The degree-$p$ map

Write $\Gamma_0(N)$ for the subgroup of $\mathrm{SL}_2(\mathbf Z)$ whose bottom-left entry is divisible by $N$. The map given by $\tau\mapsto\tau$ from level $p^2$ to level $p$ has geometric monodromy the permutation image of $\Gamma_0(p)$ acting on the left cosets of $\Gamma_0(p^2)$. Indeed, off the cusps and elliptic points this is the usual covering attached to the subgroup inclusion. The common central element $-I$ acts trivially. Filling finitely many punctures leaves the same function-field extension. The identification of monodromy with the Galois group of its normal closure follows by taking the kernel of the action on the fiber.

For $A=\left(\begin{smallmatrix}a&b\\pc&d\end{smallmatrix}\right)$ in $\Gamma_0(p)$, its action on the lifts of the line $(1,0)$ modulo $p$, written as lines $(1,pz)$ modulo $p^2$, is
$$
z\longmapsto \frac{c+dz}{a}=dc+d^2z\pmod p.
$$
Here $ad\equiv 1\pmod p$. The stabilizer of zero is $\Gamma_0(p^2)$, and the lower unitriangular matrices give every translation. This identifies the coset action and proves the degree is $p$. Every nonzero $d\bmod p$ occurs by taking $c=1$, choosing $a$ inverse to $d$ modulo $p$ and setting $b=(ad-1)/p$. For odd $p$ the image consists exactly of the affine maps with square multiplier. Its order is $p(p-1)/2$.

## Which function field do the eta quotients generate?

Use the notation
$$
m(\tau)=\left(\frac{\eta(p\tau)}{\eta(\tau)}\right)^k,\qquad
x(\tau)=C\left(\frac{\eta(p^2\tau)}{\eta(\tau)}\right)^e,\qquad
D=\frac{k(p-1)}{24},\qquad L=\frac{e(p^2-1)}{24}.
$$

| $p$ | $k$ | $e$ | $C$ | $D$ | $L$ |
|---|---:|---:|---:|---:|---:|
| 3 | 12 | 3 | 1 | 1 | 1 |
| 5 | 6 | 1 | 1 | 1 | 1 |
| 7 | 4 | 1 | 1 | 1 | 2 |
| 13 | 2 | 2 | 13 | 1 | 14 |
| 23 | 12 | 1 | 1 | 11 | 22 |

Newman's eta-quotient criterion [1, Theorem 1.1] applies at levels $p$ and $p^2$. The weights vanish, the two congruence sums are $\pm24D$ or $\pm24L$, and the character parameters $p^k,p^{2e}$ are squares. These modular functions have no zeros or poles off the cusps.

At prime level the cusps are $0,\infty$. With $q=\exp(2\pi i\tau)$, the product expansion gives
$$
m=q^D(1+kq+O(q^2)).
$$
Thus $m$ has divisor $D[\infty]-D[0]$ on $X_0(p)$. At level $p^2$, $x$ has orders $L,-L$ at $\infty,0$ and order zero at every intermediate cusp. This follows from [1, Remark 1.2], since for a reduced cusp $a/c$ with $p\mid c$ and $p^2\nmid c$ the order is proportional to $\gcd(c,p^2)^2/p^2-1=0$. The orders at the two end cusps follow from the product at infinity and the transformation $\eta(-1/z)=\sqrt{-iz}\,\eta(z)$.

We claim that
$$
\mathbf C(m,x)=\mathbf C(X_0(p^2)).
$$
As $e\mid k$, the field on the left contains
$$
m'=m(p\tau)=(x/C)^{k/e}/m .
$$
The only zero of $m'$ upstairs is $\infty$. In fact the denominator of the reduced cusp $pa/c$ is divisible by $p$ precisely when $p^2\mid c$, which characterizes the cusp $\infty$ of $\Gamma_0(p^2)$. This includes $c=0$. It is important here to use $m'$ since $m$ also vanishes at intermediate cusps.

Let $Y$ be the smooth projective curve of $\mathbf C(m,x)$. The fiber over the image of $\infty$ in $Y$ has only the one point, because $m'$ vanishes there. Its ramification index divides the orders of all functions from $Y$, in particular
$$
\operatorname{ord}_\infty m=D,\qquad
\operatorname{ord}_\infty(m'-m^p)=pD+1 .
$$
Indeed, the coefficient of $q^{pD+1}$ in the difference is $-pk$. The orders are coprime, so the ramification index and hence the degree of $X_0(p^2)\to Y$ are one. Consequently the minimal equation of $x$ over $\mathbf C(m)$ has degree $pD$.

These degree statements also hold over $\mathbf Q(m)$. After clearing denominators in a complex relation of $x$-degree $pD$, one has a linear dependence of finitely many monomials $m^i x^j$. Their Laurent coefficients are rational. The infinite coefficient matrix has finitely many columns, so finitely many rows span its row space over $\mathbf Q$. Its rank over $\mathbf Q$ and over $\mathbf C$ is the same. A rational relation of at most that degree follows, and a smaller degree is already impossible over $\mathbf C(m)$.

## Why level 23 fails

The genus of $X_0(23)$ is two. In the genus formula [2, §2] the index is $24$, there are two cusps and there are no elliptic points of either order. The map $m$ has prime degree $11$, with a single totally ramified point over each of zero and infinity. Riemann–Hurwitz gives total ramification $2\cdot 11+2\cdot2-2=24$. The two indicated fibers contribute $20$, leaving $4$ elsewhere.

Here is the relevant group-theoretic bound. In a transitive solvable permutation group of prime degree $D$, each nonidentity element fixes at most one letter. Indeed the last nontrivial derived subgroup is abelian and normal. Its orbits are a block system, so primality and faithfulness give transitivity. A transitive abelian permutation group acts freely, since an element fixing one letter then fixes all. It is therefore cyclic of order $D$. Labeling the letters by this cyclic group identifies it with the translations, and every element of the original group normalizes these translations. Such a permutation is affine, proving the bound.

A local monodromy permutation with $s$ moved letters contributes $s$ minus its number of nontrivial cycles to ramification, hence at least $s/2$. In degree $11$ solvability would force every positive contribution to be at least $5$. The remaining total $4$ is impossible. The geometric monodromy of $m$ is nonsolvable.

By the field-generation argument this group is a quotient of the geometric Galois group of the equation for $x$. Thus the latter is nonsolvable as well. Replacing $m$ by its twelfth root $t$ preserves the degree since $\gcd(253,12)=1$. The splitting field after this base change still has nonsolvable group, since the subgroup fixing the intersection with $\mathbf C(t)$ has cyclic quotient. Scaling $x$ by $1/t$ leaves the splitting field unchanged.

The argument works for every prime $p>11$ for which $(p-1)/2$ is prime. Indeed $p\equiv11\pmod{12}$, so the same exponents $k=12,e=1$ give $D=(p-1)/2$, $g=(p+1)/12$, and $0<2g<(D-1)/2$. The two totally ramified fibers leave precisely $2g$ in Riemann–Hurwitz. This family of counterexamples suffices to answer the question without classifying every prime.

## Why the small examples are solvable

For $p=3,5,7,13$, $D=1$ and the full geometric group is the affine group with square multipliers computed above. The geometric group is normal in the arithmetic group. For example, choose a transcendence basis of $\mathbf C$ over $\overline{\mathbf Q}$. It stays algebraically independent over the arithmetic splitting field with $\overline{\mathbf Q}$ adjoined, since $m$ is transcendental over $\mathbf C$. Each arithmetic automorphism extends to an algebraic closure of $\mathbf C(m)$ fixing that basis. The extension preserves $\mathbf C$ setwise as the relative algebraic closure of the field generated by the basis over $\mathbf Q$. It therefore normalizes the automorphisms fixing $\mathbf C(m)$, giving the assertion on the roots.

A conjugate of the unit shift by an arithmetic permutation belongs to the geometric group and acts without fixed points. In an affine group over a field, such elements are translations. Every arithmetic permutation thus has the form $z\mapsto az+b$ over $\mathbf F_p$, since it sends the unit shift to another translation by conjugation. This gives solvability and an upper bound of $p(p-1)$.

Equality follows at the cusp $0$. Under the substitution $\tau=-1/(p^2 z)$, eta inversion gives
$$
m(\tau)=p^{-k/2}/m(pz),\qquad x(\tau)=C^2p^{-e}/x(z).
$$
Now put $q=\exp(2\pi i z)$ and $w=1/(p^{k/2}m(\tau))$. Then $w=q^p(1+O(q^p))$ over $\mathbf Q$. Taking $s=w^{1/p}$ with leading term $q$, one can invert the power series to express $q$ in $s$ over $\mathbf Q$. The resulting Laurent series $X(s)$ for $x(\tau)$ has leading order $-L$, coprime to $p$. Hence $X(\zeta_p^j s)$ for $j\in\mathbf F_p$ are $p$ distinct roots in $\mathbf Q(\zeta_p)((s))$. The automorphisms $s\mapsto\zeta_p s$ and $\zeta_p\mapsto\zeta_p^a$ fixing $s$ in the latter case preserve $m$ and induce all translations and all nonzero multipliers on the roots. The arithmetic group is the full affine group.

### Checking the displayed equations

For (2) and (3) we use $p=7,13$ in the table. In (3) read $f_n$ as $(x+\cdots+x^n)m^{13-n}$, including its polynomial extension at $x=1$. Each left side has degree $p$ in $x$ with nonzero constant leading coefficient. The only possible pole is the cusp $0$ upstairs, where the pole orders of $x,m$ are $L,p$. Indeed the only cusp over $0$ under the forgetful map has denominator prime to $p$. For (2) the pole order is bounded by $\max(7\cdot2,3\cdot2+7,2\cdot7)=14$. For (3) it is bounded by $182$ since $14n+13(13-n)\le182$ and $14\cdot13=182$.

The accompanying [exact calculation](../computations/check_eta_relations.py) gives zero for every coefficient from $q^0$ through $q^{14}$ and $q^{182}$, respectively. It computes the quotient to power $r$ by multiplying $q^{r(N-1)/24}$ by $(1-q^j)^{-r}$ for $N\nmid j$. Each division by $1-q^j$ is a single forward pass of integer additions. A nonzero meromorphic function cannot have more zeros than poles counted with multiplicities. The two identities follow. Their degrees now identify the equations with the minimal equations up to constant factors.

All finite specializations of (2) and (3) in characteristic zero have solvable Galois groups over the field generated by the parameter. In fact one can first extend the constant field to the chosen field, obtaining a subgroup of the generic group. Divide by the constant leading coefficient and reduce at the discrete valuation of the parameter value. Every root is integral. The specialized splitting field lies in the residue field of the generic splitting field, whose Galois group is a quotient of the decomposition group [3]. This argument includes repeated roots. For instance at $m=0$ equation (3) becomes $x(1+x+\cdots+x^{12})=0$, so the generic order $156$ need not persist.

## The sextic for comparison

In fact (1) already has nonsolvable group over $\mathbf C(v)$. Write $v=s^5$ and $u=sU$. After division by $s^6$ the polynomial reduces at $s=0$ to $U(U^5+4)$, with six simple roots. The implicit function theorem gives six series branches. The substitution $s\mapsto\zeta_5s$ permutes the five branches with nonzero leading coefficient of $u/s$ cyclically and fixes the remaining one. Thus the group contains a five-cycle.

An intransitive group containing this cycle would fix one letter. A fixed root would belong to $\mathbf C(v)$ and, by monicity and the constant coefficient $-v^6$, would have the form $cv^j$ with $c\ne0$ and $0\le j\le6$. At $v=0$ one gets $j>0$. Comparing lowest powers in (1) then forces $j=5$ and $4c=1$. The coefficient of $v^{30}$ would be $c^6-4c^5$, a contradiction.

In a transitive group on six letters with a five-cycle the stabilizer of its fixed letter is transitive on the remaining letters, hence the action is primitive. If the group were solvable, the last nontrivial derived subgroup would again be regular abelian, now of order six. Conjugation by the five-cycle would be transitive on its five nonidentity elements, impossible since there are elements of orders two and three.

There is also an arithmetic check at $v=2$. The polynomial becomes
$$
u^6-128u^5+20u^4-80u^2+8u-64 .
$$
Modulo $13$ this is irreducible. Modulo $19$ it factors as
$$
(u+6)(u^5-u^4+7u^3-4u^2+u+2)
$$
with irreducible quintic. The [integer calculation](../computations/check_eta_relations.py) verifies irreducibility by computing the gcd with $u^{\ell^j}-u$ for all $1\le j\le\lfloor n/2\rfloor$ at the relevant prime $\ell$ and degree $n$. Both factorizations are squarefree. Lifts of the residue Frobenius [3] therefore give a six-cycle and a five-cycle.

The six-cycle gives transitivity, so the same argument proves nonsolvability for this rational specialization.

## Verification and references

[The Lean proof](../proofs/mo-155087-monodromy.lean) verifies the matrix action of $\Gamma_0(p)$, its stabilizer and transitivity, solvability of the geometric image and of permutation groups normalizing it, the prime-degree ramification obstruction with the degree-eleven specialization, and the transitive sextic criterion and its six-cycle and five-cycle corollary. It takes the geometric ramification data as hypotheses. The analytic modular-curve identifications, passage to splitting fields, and specializations are mathematical arguments in this note. The finite coefficient and factorization checks use the separate Python script. The [axiom audit](../verification/mo-155087-axioms.txt) and [arithmetic output](../verification/mo-155087-calculations.txt) are included.

1. David Savitt, [An elementary proof of Newman's eta-quotient theorem](https://arxiv.org/abs/2507.16225), Theorem 1.1, Remark 1.2 and the eta transformation laws.
2. János A. Csirik, Joseph L. Wetherell and Michael E. Zieve, [On the genera of $X_0(N)$](https://arxiv.org/abs/math/0006096), §2.
3. The Stacks Project, [Lemma 09ED](https://stacks.math.columbia.edu/tag/09ED), decomposition groups and residue-field automorphisms.
4. Fred Diamond and Jerry Shurman, [A First Course in Modular Forms](https://doi.org/10.1007/978-0-387-27226-9), Chapter 2, for modular curves as compact Riemann surfaces, cusps and ramification.
