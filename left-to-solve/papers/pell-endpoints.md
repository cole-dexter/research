# Large necessary gaps and abundant witnesses in the 392 problem

Cole Dexter (@cole-dexter) and GPT-6 via Codex are co-authors and owners of this note and its supporting calculations.

[Meyerowitz and Selfridge, *The 392 Problem*](https://math.colgate.edu/~integers/a12self/a12self.pdf), *Integers* **12A** (2012), A12, reduce the difficulty to critical intervals. We use their approach of translating intervals by units, and the periodicity of a trace center underlying their Theorem 10. Write $u=1+\sqrt2$, $u^j=Q_j+P_j\sqrt2$. At critical index $r\ge3$ put
$$
n_r=(P_{2r+1}-1)/2.
$$
A witness at $n$ consists of positive integers $m,K,H$ satisfying both
$$
n^2<mH^2<(n+1)^2,\qquad 2n^2<mK^2<2(n+1)^2.
$$
Its gap is $D=|K^2-2H^2|$. The sequence [A260896](https://oeis.org/A260896) counts distinct values of $m$. Positivity for every $n>14$ remains open. Earlier work and the current formal target are indexed on [Left to Solve](https://lefttosolve.com/p/oeis-a260896). The 582 explicit progressions below use a separate variable construction and can overlap earlier solutions.

## Results

1. For every bound $B$ there is an arithmetic progression of critical indices on which all gaps $D\le B$ are impossible. This makes the obstruction suggested by Remark 8 on page 15 of Meyerowitz and Selfridge quantitative.
2. Every arithmetic progression of critical indices has a subprogression on which **any prescribed finite number of distinct multipliers** can be found at every index $r\ge3$. The multipliers can depend on the index. In particular, within the progression excluding small gaps one can still force witnesses.
3. There are arbitrarily large indices $r$ at which the minimum gap of an actual witness satisfies
$$
(2-o(1))\log r\ \le\ D_{\min}(r)\ \ll\ (\log r)^2.
$$
The logarithm is natural. The upper bound guarantees that the minimum is over a nonempty set.

We also give a simultaneous quantitative result. For any fixed $0<\eta<2$, arbitrarily large critical indices need a gap at least $(\eta-o(1))\log r$ yet admit at least a positive constant times $\sqrt{\log r/\log\log r}$ distinct multipliers.

## An exact exclusion test

Throughout, a bar denotes conjugation in $\mathbb Z[\sqrt2]$ or its fraction field. Absorb any common factor of $K,H$ into $m$ by multiplying $m$ by its square. This only reduces the gap. For a primitive pair we claim that
$$
u^{r-1}\equiv1\pmod{2D^2}\quad\Longrightarrow\quad\text{no witness with this gap}.
$$
Congruences in the quadratic ring hold in both integer coordinates.

Put $Z=u^{2r+1}>470$, $F=K+H\sqrt2$, $S=\sqrt m F$, $\alpha=F u^{-r}=a+b\sqrt2$ and $\beta=\bar\alpha$. Thus $\alpha>0$, $|\alpha\beta|=D$ and $(a,b)$ is primitive since $u$ is a unit. From the inequalities for $K,H$ we have
$$
|S-(Z+Z^{-1})/2|<\sqrt2,\qquad \sqrt m|\bar F|<\sqrt2.
$$
In particular $|S-Z/2|<1.42$. Put $A=\alpha^2$, $B'=\beta^2$ and $V=Z^2/(4F^2)$. The following bounds are uniform in the gap.
$$
\begin{aligned}
A|m-V| &= u|S^2-Z^2/4|/Z <3.5,\\
D^2\bar V &= F^2/(4Z^2)\le S^2/(4Z^2)<1/15,\\
|\beta|/\alpha &= D/A<1.42 Z/(u S)<1.2.
\end{aligned}
$$
For the first bound use $S+Z/2<1.01Z$, for the second $S<0.51 Z$ and for the last $S>Z/2-1.42$.

For a fixed $\alpha$ define
$$
C_j=\frac{u^{2j+2}}{4\alpha^2}+\frac{u^{-2j-2}}{4\beta^2}
=\frac{x_j^2+2y_j^2}{2D^2},\qquad x_j+y_j\sqrt2=u^{j+1}\beta.
$$
We have $C_r=V+\bar V$. Under the displayed congruence, $C_r-C_1$ is integral. Set $z=m-(C_r-C_1)$ and $T=D^2 C_1=(u^4 B'+u^{-4}A)/4$. Then
$$
1/2\le |z A B'-T| < 3.5 B'+1/15.
$$
For the lower bound, $x_1,y_1$ are coprime. If $x_1$ is odd the numerator of $C_1$ is odd. Otherwise $y_1$ is odd and $D$ is even, so the numerator is $2$ modulo $4$ while the denominator is divisible by $4$. The upper bound follows from the two errors for $V$ and $\bar V$.

It follows that $B'>0.12$. Since $8 B'\le T\le 8.5 B'+0.0075 A$, the integer $z$ is positive and
$$
A B' < 12 B'+0.0075 A+1/15.
$$
Thus $A<(3.75)^2$. Now $\alpha<3.75$ and $|\beta|<1.2\alpha$ force $a,b\ge0$ since $2a=\alpha+\beta$ and $2b\sqrt2=\alpha-\beta$ are both greater than $-0.75$. Primitivity leaves just $1,\sqrt2,u,\sqrt2 u$ for $\alpha$.

Multiplying a pair by $\sqrt2$ exchanges the tests and can be absorbed by doubling $m$ for the original pair. For $(k,h)=(Q_r,P_r)$ or $(Q_{r+1},P_{r+1})$, expanding $u^{2r+1}$ gives
$$
n_r=\begin{cases}
2h^2\pm kh & k^2=2h^2+1,\\
k^2\pm kh & k^2=2h^2-1,
\end{cases}
$$
with plus for the first pair and minus for the second. In the first case $m$ would lie strictly between $(2h\pm k)^2$ and $(2h\pm k)^2+1$. In the second the endpoints are $2(k\pm h)^2$ and $2(k\pm h)^2+1$. This is impossible, completing the exclusion test.

## A progression avoiding every small gap

It suffices to take integer $B\ge7$. Write $h_p=\lfloor\log_p B\rfloor$. Let $\mathcal P_B$ be the odd primes $p\le B$ with $p\equiv\pm1\bmod 8$. Set
$$
M_B=\operatorname{lcm}\left(2^{2h_2+1},\, (p-1)p^{2h_p-1}\ (p\in\mathcal P_B)\right).
$$
Each odd prime dividing a primitive gap $D\le B$ belongs to $\mathcal P_B$. Indeed $K^2\equiv 2H^2\bmod p$ and $H$ is invertible modulo $p$, so the supplementary law for $2$ applies. The two square roots of $2$ modulo $p$ identify the quadratic ring modulo $p$ with a product of two prime fields. Thus $u^{p-1}\equiv1\bmod p$. Raising to the $p$th power lifts the congruence by at least one power of $p$ by the binomial theorem. At $2$ start with $u^2\equiv1\bmod 2$. Consequently $u^{M_B}\equiv1\bmod 2D^2$, and the exclusion test rules out every such gap at $r\equiv1\bmod M_B$. The reduction to primitive pairs rules out all gaps up to $B$.

The size of this period is
$$
\log M_B=(1/2+o(1)) B.
$$
Indeed the prime number theorem in arithmetic progressions gives $\sum_{p\in\mathcal P_B}\log p\sim B/2$. Extra exponents at $p\le\sqrt B$ cost $O(\sqrt B\log B)$ in the logarithm. It remains to see that $\log\operatorname{lcm}_{p\in\mathcal P_B}(p-1)=o(B)$. The contribution from higher powers again costs $O(\sqrt B\log B)$, and primes $q\le\epsilon B$ contribute $O(\epsilon B)$ for fixed $\epsilon>0$ by the prime number theorem. Each remaining prime divisor gives a prime $p=kq+1$ for some integer $1\le k\le1/\epsilon$.

For fixed $k$, the primes $q$ such that $kq+1$ is prime have relative density zero among primes. Sieve by any finite set of odd primes $\ell\nmid k$. Apart from finitely many exceptions one nonzero residue of $q$ modulo each $\ell$ is forbidden. By the prime number theorem for the fixed product modulus the upper relative density is at most $\prod_\ell(1-1/(\ell-1))$. The divergence of the sum of reciprocal primes makes this arbitrarily small. Thus for fixed $\epsilon$ the remaining primes contribute $o(B)$ in the logarithm. Let $\epsilon$ decrease to zero. This proves the period estimate.

## Forcing witnesses in an arbitrary progression

Fix a progression $r\equiv r_0\bmod M$ with $M\ge1$. Choose $a$ from $v_7(M)+1,v_7(M)+2$ and an integer $k$ so that
$$
D=7^a,\quad \alpha=(3+\sqrt2)^a u^k,\quad
x=\frac{\sqrt2 u D}{\alpha^2}\in[0.7,3.2].
$$
To see that this is possible, first take the smaller $a$ and normalize $x$ by powers of $u^2$ to $[2-\sqrt2,2+\sqrt2)$, whose endpoint ratio is $u^2$. Increasing $a$ by one multiplies $x$ by $q=(3-\sqrt2)/(3+\sqrt2)$. For $x<0.7$ use $u^2 q x$, which lies in $[1.2,1.5]$. For $x>3.2$ use $qx$, which lies in $[1.1,1.3]$.

Take $s=\operatorname{lcm}(M,6\cdot7^{a-1})$. Then
$$
u^s=1+D\lambda,\qquad \lambda\in 2\mathbb Z[\sqrt2],\qquad
\lambda\equiv c\sqrt2\bmod7,\quad 7\nmid c.
$$
Indeed $u^6=99+70\sqrt2=1+7(14+10\sqrt2)$. Each seventh power increases the exponent of $7$ by exactly one and preserves the leading coefficient modulo $7$ after division. The remaining factor $s/(6\cdot7^{a-1})$ is coprime to $7$. Evenness follows from $s$ even and $D$ odd.

Write $\rho$ for the rational coefficient of an element of the quadratic ring. With $\beta=\bar\alpha$ as before, the trace formula gives for integers $t\ge0$
$$
C_{r_0+st}-C_{r_0}\equiv
\frac{t}{D}\rho\!\left(\lambda (u^{r_0+1}\beta)^2\right)\pmod1.
$$
Indeed $u^{2st}\equiv1+2Dt\lambda\bmod 2D^2$ by evenness of $\lambda$. The integer coefficient multiplying $t/D$ is a unit modulo $7$. In the two components obtained by evaluating $\sqrt2$ at $3,-3$ modulo $7$, the element $\beta$ is zero in exactly one component, whereas $\lambda$ and $u$ are invertible in both. Taking the average of the two components gives a nonzero rational coefficient modulo $7$. Thus as $t$ runs from $1$ to $D$ the trace centers form an equally spaced grid modulo one. There is a residue $t_0\bmod D$ with
$$
|m-C_r|\le 1/(2D)
$$
for some integer $m$ at every $r=r_0+st$ with $t\equiv t_0\bmod D$.

### Verifying the strict inequalities

For $r\ge3$ in this class set $F=\alpha u^r=K+H\sqrt2$, $\delta=\bar F/F$, $Z=u^{2r+1}$ and $V=Z^2/(4F^2)$ as before. We have
$$
F^2=\sqrt2 D Z/x,\qquad |\delta|=x/(\sqrt2 Z)<3/Z,\qquad
\bar V=\sqrt2/(4DxZ)<1/(DZ).
$$
Hence $K,H$ are positive integers and $D|m-V|\le1/2+1/Z$. Since $n_r=(Z+Z^{-1}-2\sqrt2)/(4\sqrt2)$, the required tests for the two signs are exactly
$$
D\left|m(1\pm\delta)^2-V-\frac{10+Z^{-2}}{4F^2}\right|<x(1+Z^{-2}).
$$
The left hand side is bounded by
$$
(1/2+1/Z)(1+3/Z)^2+x^2/4+x^3/(8\sqrt2 Z)+(10+Z^{-2})x/(4\sqrt2 Z)
\le 1/2+x^2/4+20/Z.
$$
Here the middle terms bound $DV(2|\delta|+\delta^2)$. The last estimate uses $x\le3.2$ and $Z>470$. Concavity gives $x-x^2/4\ge0.5775$ on the indicated interval, so both strict tests hold. They imply $m>0$.

This produces an entire subprogression of witnesses. Replacing $M$ by $sD$ and starting within that subprogression gives a strictly larger exponent $a$ and preserves the earlier witnesses. Iterating gives any fixed number of distinct gaps. Each multiplier satisfies $m\ge2$ because no integer square lies strictly between consecutive squares. Therefore the admissible open intervals for $H$ and $K$ have lengths $1/\sqrt m$ and $\sqrt{2/m}$ at most one, so the distinct gaps also yield distinct multipliers at each index $r\ge3$ in the subprogression.

Finally start with $r_0=1$ and $M=M_B$. For $h=\lfloor\log_7 B\rfloor$ we have $v_7(M)=2h-1$ because $v_7(p-1)\le h$. Thus $D\le 7B^2$ and $s\le7M$. Taking $1\le t_0\le D$ gives
$$
M<r=1+s t_0\le 1+49 M B^2,\qquad B<D_{\min}(r)\le 7B^2.
$$
Since $\log r=(1/2+o(1))B$, this proves the claimed logarithmic lower and quadratic logarithmic upper bounds.

## How many different multipliers can be forced?

Let $W(r)$ denote the number of distinct $m$ at $n_r$. In **every** arithmetic progression of critical indices there are arbitrarily large $r$ with
$$
W(r)\ \ge\ \left(\frac{2}{\sqrt{\log u}}-o(1)\right)
             \sqrt{\frac{\log r}{\log\log r}}.
$$
We extend the preceding construction to many different primes. This does not require assumptions on the occurrence of Wieferich primes.

### One prime at a time

Let $p\equiv\pm1\bmod8$ be an odd prime. Pick $\pi$ generating one of the prime ideals over $p$, with $\pi>0$. Such a generator exists since $\mathbb Z[\sqrt2]$ is Euclidean for the absolute norm. Indeed rounding the two coefficients of a quotient in the field to the nearest integers leaves errors $c,d$ of magnitude at most $1/2$, and $|c^2-2d^2|\le1/2$. The ideal defined by either evaluation at a square root of $2$ modulo $p$ has index $p$, so $|N(\pi)|=p$ by the determinant of multiplication by $\pi$. Hence $\pi$ is zero in precisely one of the two components modulo $p$.

Given the current modulus $M$, take $s=\operatorname{lcm}(M,p-1)$ and set
$$
a=v_p(u^s-1),\qquad D=p^a,\qquad \lambda=(u^s-1)/D.
$$
Here the valuation of a ring element is the largest exponent for which both integer coefficients are divisible by that prime power. Thus $a\ge1$. Since $s$ is even, $\lambda$ is even and $N(1+D\lambda)=1$ implies $\lambda+\bar\lambda\equiv0\bmod p$. The two components of $\lambda$ modulo $p$ are therefore nonzero opposites by maximality of $a$.

Choose $\alpha=\pi^a u^k$ with $1<t=\alpha/\sqrt D<u$. Equality at either endpoint would make $\alpha$ or $\alpha/u$ have its two embeddings equal in absolute value. It would be rational or a multiple of $\sqrt2$ by an integer, inconsistent with vanishing in just one component modulo $p$. The grid argument above now applies with $p$ in place of $7$ and produces a subprogression of modulus $sD$ on which $|m-C_r|\le1/(2D)$.

Set $L=2-\sqrt2$, $U=2+\sqrt2$, so $x=U/t^2\in(L,U)$. Comparing the absolute values of the embeddings of $\alpha$ and then of $\alpha/u$ gives
$$
t-1/t\ge 2/\sqrt D,\qquad u/t-t/u\ge 2/\sqrt D.
$$
Indeed the positive difference of the absolute embeddings of $c+d\sqrt2$ is either $2|c|$ or $2|d|\sqrt2$. Consequently
$$
U-x=(U/t)(t-1/t)\ge 2\sqrt2/\sqrt D,\qquad
x-L=L(u/t)(u/t-t/u)\ge2L/\sqrt D.
$$
At least one difference is at least $\sqrt2$. Therefore
$$
x-x^2/4-1/2=(U-x)(x-L)/4\ge(\sqrt2-1)/\sqrt D.
$$
The bound $20/Z$ on the remaining error still holds throughout $[L,U]$. Indeed $|\delta|\le3/Z$ and $\bar V<1/(DZ)$ still hold, and the coefficients of $1/Z$ from the three error terms in the preceding estimate are at most $4.1,3.6,6.1$ respectively. If $r\ge\max(3,D)$, then $Z>100\sqrt r$ by induction, making $20/Z$ strictly smaller than this margin. Thus the subprogression yields witnesses throughout that range.

### Counting primes and controlling the period

Starting from a fixed progression, use all primes in $\mathcal P_Y$ greater than the initial modulus, in increasing order. At each stage $p\nmid M$ since earlier factors came from smaller primes. The binomial theorem thus gives $a=v_p(u^{p-1}-1)$ because $s/(p-1)$ is coprime to $p$. There is no need to bound this valuation by an absolute constant. We have
$$
D^2\mid |N(u^{p-1}-1)|=u^{p-1}+u^{1-p}-2<u^{p-1}.
$$
The updated modulus is at most $M(p-1)D$. Let $M_*$ be the final modulus. By the prime number theorem in progressions and partial summation,
$$
\log M_*\le O(Y)+\tfrac12\log u\sum_{p\in\mathcal P_Y}p
=\left(\frac{\log u}{8}+o(1)\right)\frac{Y^2}{\log Y}.
$$
Take the representative of the final residue in $[M_*,2M_*)$. It tends to infinity since every chosen $D$ divides $M_*$. The margin condition holds simultaneously for all these gaps. The distinct gaps yield distinct multipliers, numbering at least $(1/2+o(1))Y/\log Y$. The function $z\mapsto\sqrt{z/\log z}$ increases for $z>e$. Applying the upper bound for $\log r$ to this function gives the claimed lower bound for $W(r)$.

### Simultaneous large gaps and many witnesses

For any fixed $0<\eta<2$ there are arbitrarily large $r$ satisfying both
$$
(\eta-o(1))\log r\le D_{\min}(r)\ll_\eta(\log r)^2,\qquad
W(r)\ge \left(2\sqrt{\frac{1-\eta/2}{\log u}}-o(1)\right)
\sqrt{\frac{\log r}{\log\log r}}.
$$
To see this start with $r\equiv1\bmod M_B$ and use every $p\in\mathcal P_Y$ with $Y=c\sqrt{B\log B}$ for fixed $c>0$. For large $B$, $Y<B$ so $p-1$ already divides $M_B$ and $s=M$ at every step. Previous steps have only multiplied $M_B$ by powers of other primes, so
$$
a=v_p(u^{p-1}-1)+v_p(M_B).
$$
This follows by expanding each $p$th power, which raises the exact valuation by one for odd $p$. The extra logarithmic cost $\sum_{p\in\mathcal P_Y}v_p(M_B)\log p$ is $O(Y\log B)=o(B)$, since each summand is at most $2\log B$. In particular the gap supplied by $7$ is $7^{2\lfloor\log_7 B\rfloor}\le B^2$. With the same choice of representative we obtain
$$
(1/2+o(1))B\le\log r\le(1/2+c^2\log u/4+o(1))B,\qquad
W(r)\ge(c-o(1))\sqrt{B/\log B}.
$$
The initial progression ensures $D_{\min}(r)>B$. Taking $\eta=(1/2+c^2\log u/4)^{-1}$ proves the simultaneous bounds.


## A variable pair of Pell combinations

Take an integer $2\le J\le20$, odd integers $0<|b|<a\le21$, an even integer $d\ge200$, and an odd integer $|e|\le15$. Put $2r+1=(J+1)d+e$ and $A=(1+J/2)d+e$. Define
$$
K+H\sqrt2=(a u^A+b u^{A-d})/2,
\qquad
m=\frac{\displaystyle 2\sum_{j=0}^{J-1}(j+1)(-b)^j a^{J-j}Q_{(J-j)d}+(J+1)(-b)^J}{a^{J+2}}.
$$
The two Pell vectors agree modulo 2, so $K,H$ are integers. Both are positive by the growth of the Pell sequences. Set $q=-b/a$ and $w=u^e$. A sufficient pair of tests is that $m$ is integral and
$$
4\sqrt2 w-w^2|Jq^{J-1}-(J+2)q^{J+1}|-2|q|>10^{-6}.
$$

To prove this, take $T=u^d$, $Z=wT^{J+1}$, $F=wT^{J/2}(aT+b)$ and $G=(-1)^A w^{-1}T^{-J/2}(a/T+b)$. Then $K=(F+G)/4$, $H=(F-G)/(4\sqrt2)$, and $n=(Z+Z^{-1}-2\sqrt2)/(4\sqrt2)$. The desired inequalities follow if for either sign
$$
\left|m(F\pm G)^2-Z^2-Z^{-2}-10\right|<4\sqrt2(Z+Z^{-1}).
$$
View the expression inside absolute values as a Laurent polynomial in $T$. Even when $J$ is odd the square has integral exponents. By the trace formula,
$$
a^2m=\sum_{j=0}^{J-1}(j+1)q^j(T^{J-j}+T^{j-J})+(J+1)q^J.
$$
The nonnegative-power part is the truncation of $T^J(1-q/T)^{-2}$. Multiplication by $F^2$ and subtraction of $Z^2$ thus cancels every power higher than $J+1$. At $T^{J+1}$ the first reflected term contributes $Jq^{J-1}$ and the first omitted term contributes $-(J+2)q^{J+1}$, both scaled by $w^2$. The cross term contributes $\pm(-1)^A 2b/a$, and $mG^2$ has degree at most zero. This proves the required leading bound.

For completeness, the sum of absolute coefficients of $m$ is at most $2\sum_{j=1}^{21} j=462$. Both $w$ and $w^{-1}$ are at most $3^{15}$, so the sum of absolute coefficients in the entire expression is bounded by
$$
462(84\cdot3^{15})^2+2\cdot3^{30}+10<10^{22}.
$$
All lower terms therefore contribute at most $10^{22}T^J<10^{-6}T^{J+1}$ since $T>2^{200}$. This proves the tests suffice, including positivity of $m$.

## Arithmetic certificates

For example take $J=4$, $a=5$, $b=-1$, $d\equiv\pm326\pmod{7500}$ and $e\in\{-3,-1,1,3,5\}$. After dividing numerator and denominator by five the denominator is $3125$ and the numerator is $250Q_{4d}+100Q_{3d}+30Q_{2d}+8Q_d+1$. It is zero modulo $3125$ at either residue for $d$, and $u^{7500}\equiv1\pmod{3125}$ in $\mathbb Z[\sqrt2]$. Thus these are ten infinite progressions of $r$. Taking $b=1$ and $d\equiv\pm3424\pmod{7500}$ gives another ten.

More generally the congruence check at a single $d$ with period $R$ uses only $u^R\equiv1\pmod{a^{J+1}}$, because the nonconstant numerator coefficients all contain $a$. The script `families.py` produces `residues.json`, whose rows $(M,N,J,a,b,d,e)$ assert the formula for $r=N+Mt$, using $d+Rt$ in place of $d$, where $R=2M/(J+1)$ and $t\ge0$. The separate script `verify.py` checks all 582 progressions with exact modular powers and rational bounds on $\sqrt2$.

The union of these 582 progressions has natural density between $0.00115936839$ and $0.00115936842$ among indices $r$. The script `verify.py` uses exact inclusion-exclusion for the moduli at most $10^{12}$ and bounds the additional density by the sum of the reciprocals of the remaining moduli. Thus the density left by this construction alone is between $0.99884063158$ and $0.99884063161$. This says nothing about the density of unsolved instances after other methods are applied.

## Verification and scope

The [Lean file](../proofs/pell-endpoints.lean) verifies the scalar interval bounds, the trace separation for primitive pairs, the bound on both embeddings, enumeration of the four surviving starters and the strict endpoint contradictions, including scaling and interchange of the two tests. The connection to quadratic units, the congruence and density arguments, and the constructions are written mathematics.

The script [gaps.py](../computations/pell/gaps.py) implements the construction using powers of seven and tests the trace and strict inequalities at sample indices. For example, the gap $49$ works at $r=30241$ and $r=129025$, where the exclusion test rules out gaps up to $7$ and $10$ respectively. At $r=348$ the script exhibits two distinct multipliers.

The [calculation directory](../computations/pell) contains a progression generator and a separate checker. Run `python3 -I computations/pell/verify.py` from the repository root to check the distributed certificates. For the search use `python3 -I computations/pell/families.py`. Floating point is used only to shortlist candidates. The checker uses its own Pell implementation and exact arithmetic throughout. The [test record](../verification/pell-endpoints.txt) includes a direct check of the strict inequalities at the 28 first terms with $d\le10000$.
