# Two phases for a Kummer function and the exact role of regularity

Cole Dexter (@cole-dexter) and GPT-6 via Codex are co-authors and owners of this note, its computations and its Lean proofs.

**Scope of verification.** The [Lean theorem](../statements/mo-477841.lean) and [proof](../proofs/mo-477841.lean) give all orders for the special function specified by its first-order system, uniformly on compact real intervals. Identification with the classical hypergeometric series, the whole-line estimate and the results on general coefficients are written arguments.

[Gnaphalium's question on MathOverflow](https://mathoverflow.net/questions/477841) asks for the small-$\varepsilon$ expansion of
$$
x(t)={}_1F_1\!\left(\frac{i}{4\varepsilon},\frac12,\frac{i t^2}{\varepsilon}\right)
$$
and whether a universal expansion exists for
$$
\varepsilon^2 x''-2i\varepsilon h(t)x'+x=0,\qquad x(0)=1,\qquad x'(0)=0 .
\tag{1}
$$
All times below are real and $\varepsilon\downarrow0$. The displayed special function solves (1) with $h(t)=t$ by [Kummer's equation](https://dlmf.nist.gov/13.2#E1).

For clarity, write $\xi=1/\varepsilon$, $z=i\xi t^2$ and $x(t)=M(z)$. The equation $zM''+(1/2-z)M'-(i\xi/4)M=0$ gives
$$
x''=4i\xi(zM''+\tfrac12 M')=2i\xi t x'-\xi^2 x.
$$
The series at zero gives $x(0)=1$ and $x'(0)=0$. Conversely, the resulting linear system with continuous coefficients has a unique solution. This explains the initial value characterization in the Lean theorem.

## The answer for the special function

Put
$$
\theta=\arctan t,\qquad s=\frac{t\sqrt{1+t^2}+\operatorname{arsinh}t}{2}.
$$
Uniformly on the entire real line,
$$
x(t)=e^{it^2/(2\varepsilon)}
 \left(\cos\frac{\theta}{2}\cos\frac{s}{\varepsilon}
 -i\sin\frac{\theta}{2}\sin\frac{s}{\varepsilon}\right)+O(\varepsilon).
\tag{2}
$$
The recursion below gives every higher order with a uniform absolute error. In particular the [suggested cosine approximation](https://mathoverflow.net/a/478078) fails even with an additive $o(1)$ error at any fixed $t\ne0$. The modulus of the leading term in (2) is at most $\cos(\theta/2)<1$, while $\cos(t/\varepsilon)=1$ along $\varepsilon=|t|/(2\pi n)$. Replacing a rising factorial by a power for each fixed index gives no control of the summed error here. The [Mehler–Heine result cited in that answer](https://publications.mfo.de/bitstream/handle/mfo/1069/OWP2013_23.pdf) concerns scaled arguments in compact sets.

For arbitrary $h$ one must specify what counts as an expansion. For smooth real $h$, two real phases with power series amplitudes suffice on compact intervals. For some continuous monotone real $h$, even at one fixed time there is **no** approximation to $o(1)$ by any finite sum $\sum_j c_j e^{i\lambda_j/\varepsilon}$ with $c_j\in\mathbb C$ and $\lambda_j\in\mathbb R$ independent of $\varepsilon$. We give a necessary and sufficient Fourier condition for such leading terms throughout an interval.

## The recursion for smooth coefficients

Let $\xi=1/\varepsilon$ and set
$$
A(t)=\int_0^t h(r)\,dr,\qquad s(t)=\int_0^t\sqrt{1+h(r)^2}\,dr,
\qquad \theta(s(t))=\arctan h(t).
$$
Let $R(\alpha)$ denote counterclockwise planar rotation, $J=R(\pi/2)$, $S=\left(\begin{smallmatrix}0&1\\1&0\end{smallmatrix}\right)$, $Q=R(\theta/2)$, and $e_1=(1,0)^T$. Equation (1) gives
$$
\Psi=\binom{x}{-i\varepsilon x'},\qquad
\frac{d\Psi}{dt}=i\xi
\begin{pmatrix}0&1\\1&2h\end{pmatrix}\Psi,\qquad \Psi(0)=e_1.
$$
The matrix is $hI+\sqrt{1+h^2}\,QSQ^T$. Thus $\Psi=e^{i\xi A}QV$ gives, with primes now in $s$,
$$
V'=i\xi SV+KV,\qquad K=-\tfrac12\theta'J,\qquad v_*=V(0)=Q(0)^Te_1.
$$
The evolution preserves the Euclidean norm.

In the formal proof for $h=t$ we use scalar coordinates $u=(V_1+V_2)/2$, $v=(V_2-V_1)/2$. They obey $u'=i\xi u+qv$, $v'=-i\xi v-qu$ with $q=\theta'/2$, $u(0)=1/2$, $v(0)=-1/2$. The combination $(\cos(\theta/2)-\sin(\theta/2))u-(\cos(\theta/2)+\sin(\theta/2))v$ recovers $e^{-i\xi A}x$.

For $\rho=\pm1$ put $P_\rho=(I+\rho S)/2$ and $v_{\rho,0}=P_\rho v_*$. The answer through order $N$ is
$$
\Psi(t)=\sum_{\rho=\pm1} e^{i\xi(A(t)+\rho s(t))}
 Q(s(t))\sum_{j=0}^N\varepsilon^j v_{\rho,j}(s(t))
 +O(\varepsilon^{N+1}).
\tag{3}
$$
Take the first component for $x$. Given order $j$, compute both transverse parts
$$
b_{\rho,j+1}=\frac{i\rho}{2}P_{-\rho}(v'_{\rho,j}-Kv_{\rho,j}).
$$
Then put
$$
v_{\rho,j+1}(s)=b_{\rho,j+1}(s)-b_{-\rho,j+1}(0)
 +\int_0^s P_\rho K(u)b_{\rho,j+1}(u)\,du .
$$
Indeed $P_\rho K P_\rho=0$, so $P_\rho(v'_{\rho,j}-Kv_{\rho,j})=0$ for all $j$, and
$$
v'_{\rho,j}-Kv_{\rho,j}=i(S-\rho I)v_{\rho,j+1}.
$$
The higher order initial terms cancel in pairs. Truncate at $N+1$. The residual in the equation for $V$ is precisely
$$
\varepsilon^{N+1}\sum_{\rho=\pm1} e^{i\xi\rho s}(v'_{\rho,N+1}-Kv_{\rho,N+1}).
$$
By unitarity the error is bounded by the integral of its norm between $0$ and $s$. Dropping the last term proves (3) on compact intervals. This is the usual gapped adiabatic expansion in explicit coordinates.

For $h=t$, $\theta'=(1+t^2)^{-3/2}$ in the $s$ variable, and $d/ds=(1+t^2)^{-1/2}d/dt$. Thus $K$ and all its derivatives are bounded and integrable in $s$ on $\mathbb R$. The recursion inductively gives bounded $v_{\rho,j}$ with all positive derivatives bounded and integrable. In particular each $b_{\rho,j+1}$ and all its derivatives are bounded and integrable, and its displayed integral correction is bounded. This proves global uniformity, and the first component of order zero gives (2).

## A criterion for continuous coefficients of bounded variation

Let $h$ be real, continuous and of bounded variation on $[0,T]$, $T>0$. Regard $\mu=d\theta$ as a finite atomless signed measure in the variable $s$ on $[0,L]$, $L=s(T)$. The following three properties are equivalent.

1. At **each** $t\in[0,T]$, $x(t)$ differs from some finite sum of real-frequency exponentials in $\xi$ by $o(1)$. No uniformity or prior choice of phases is required.
2. The order-zero term of (3) approximates the full vector uniformly with error $o(1)$.
3. The measure $\mu$ is Rajchman, meaning $\int e^{i\lambda u}\,d\mu(u)\to0$ as $|\lambda|\to\infty$.

In particular absolute continuity of $h$ suffices by the Riemann–Lebesgue lemma.

To prove this, put $W_\xi=e^{-i\xi Ss}V$. The chain and product rules for continuous functions of bounded variation give
$$
W_\xi(s)=v_*-\tfrac12\int_0^s M_\xi(u)W_\xi(u)\,d\mu(u),
\qquad M_\xi(u)=e^{-i\xi S u}J e^{i\xi S u}=J e^{2i\xi Su}.
\tag{4}
$$
Both $M_\xi$ and the evolution of $W_\xi$ are unitary. The variation of $W_\xi$ on each interval is at most half the total variation of $\mu$ there.

If (3) in the numbered list holds, every restriction of $\mu$ to an interval is Rajchman. Indeed, approximate the indicator in $L^1(|\mu|)$ by continuous functions and then uniformly approximate these by finite exponential sums. Hence $\int_0^s M_\xi\,d\mu\to0$ uniformly in $s$ by atomlessness and equicontinuity. Integration by parts in (4), using the uniform variation bound, gives $W_\xi\to v_*$ uniformly. This is property 2, which implies 1.

For necessity first fix $t$. The scalar difference between $x(t)$ and the zeroth order expression is the Fourier transform of a finite atomless complex measure in the frequency variable. To see it, iterate (4). The $k$th term has norm at most $(|\mu|([0,L])/2)^k/k!$. Expand each $M_\xi(u)$ as $\sum_{\rho=\pm1}JP_\rho e^{2i\rho\xi u}$. For $k\ge1$, each summand after taking the first component of $\Psi$ is an integral of
$$
\exp\!\left(i\xi\left[A(t)\pm s(t)+2\sum_{\ell=1}^k\rho_\ell u_\ell\right]\right)
$$
against a constant multiple of $\mu^{\otimes k}$ on an ordered simplex. Every level set of the phase has zero product variation by fixing all but one coordinate. The pushforward measures are therefore atomless. Their variations sum to a finite number since the expansion adds at most $2^{k+1}$ summands of norm bounded by the preceding factorial estimate.

A Fourier transform of such a measure has zero averaged coefficient at every frequency $\lambda$. Multiply by $e^{-i\lambda\xi}$ and average over $0\le\xi\le R$, then use dominated convergence as $R\to\infty$. Consequently under property 1 the proposed finite sum must coincide with the zeroth order expression, after combining like frequencies. The scalar error tends to zero pointwise.

Take any sequence $\xi\to\infty$ and extract a uniformly convergent subsequence $W_\xi\to W$ by the variation bound and atomlessness. Write $a_\rho(s)=e_1^T Q(s)P_\rho(W(s)-v_*)$. Removing the common phase, the scalar error equals $\sum_{\rho}e^{i\rho\xi s}a_\rho(s)+o(1)$ uniformly in $s$, where only the last remainder uses subsequence convergence. Integrating its squared modulus gives
$$
0=\int_0^L(|a_+(s)|^2+|a_-(s)|^2)\,ds
$$
by dominated convergence and the Riemann–Lebesgue lemma on the cross term. Both eigendirections have nonzero first component after rotation since $|\theta|<\pi/2$. Thus $W=v_*$, proving uniform convergence for the full family. Substitution in (4) at $s=L$ now gives $\int M_\xi v_*\,d\mu\to0$. Its two components along the orthogonal nonzero vectors $JP_\rho v_*$ yield property 3.

## A continuous monotone counterexample at a fixed time

Let $X=\sum_{j\ge1}2B_j3^{-j}$ with independent fair bits $B_j$, and let $\nu$ be the distribution of $1/4+X/3$. On $0\le s\le1$ set
$$
\theta(s)=\eta\,\nu([0,s]),\qquad
t(s)=\int_0^s\cos\theta(r)\,dr,\qquad h(t(s))=\tan\theta(s),
$$
where $\eta>0$ is sufficiently small. The change of variables is bi-Lipschitz and gives precisely the gap time used above. The coefficient is continuous, monotone and Hölder of exponent $\log 2/\log 3$ by the standard Cantor interval construction. It can be extended by constants at both ends.

Here $v_*=e_1$. At $s=1$ and $\xi=\pi n$ for integers $n$, $e^{i\xi S}=(-1)^n I$. After removing the unit scalar $(-1)^n e^{i\xi A}$, the difference between $x(t(1))$ and its order-zero expression is
$$
\frac{i\eta}{2}\int \sin(2\pi n u)\,d\nu(u)+O(\eta^2),
$$
uniformly in $n$, by the first iterate of (4) and $Q(1)=I+O(\eta)$. For $n=3^k$, $k\ge1$, dropping the first $k-1$ ternary digits gives
$$
\int e^{2\pi i n u}\,d\nu(u)
 =i^{3^k}\mathbb E e^{2\pi i X},\qquad
\mathbb E e^{2\pi i X}=-\prod_{j\ge1}\cos(2\pi/3^j)\ne0 .
$$
The product is real with no vanishing factor and a summable tail of deviations from one. Thus the discrepancy stays bounded away from zero for fixed small $\eta$. The averaged-coefficient argument at this single endpoint rules out **every** finite-phase leading approximation there. This gives a negative answer for arbitrary coefficients already within the continuous real class.
